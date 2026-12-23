//! Stage III (`III. Verify and audit`): Deterministic Bidirectional Miri Oracle.
//!
//! Executes isolated `cargo +nightly miri test` (and optional `-Zmiri-tree-borrows`
//! / `const` CTFE `cargo check`) probes on Agent-generated or benchmark harnesses,
//! parses Miri diagnostics into structured UB classifications, and computes
//! Stage III verdicts:
//! - `positive_baseline`: verifies that a contract-compliant call runs cleanly under Miri.
//! - `negative_witness`: verifies that violating a Stage II `Residual` predicate reproduces UB.
//! - `discharge_falsification`: probes `¬d_j` for Stage II `Discharged` predicates marked
//!   `miri_falsification_probe_applicable = true`; if Miri detects UB, triggers
//!   `demote_discharge_to_residual = true`.
//! - `audit_witness`: verifies whether a call obeying existing `# Safety` (`Contract D`)
//!   triggers UB under Miri (`Confirmed_Defect` vs `Refuted_False_Positive` vs
//!   `Unresolved_Static_Concern`).

use crate::cli::VerifyMiriArgs;
use serde::{Deserialize, Serialize};
use std::{
    collections::BTreeMap,
    fs,
    io::Read,
    path::{Path, PathBuf},
    process::{Command, Stdio},
    thread,
    time::{Duration, Instant, SystemTime, UNIX_EPOCH},
};

#[derive(Debug, Clone, Deserialize, Serialize)]
pub struct TargetCrateDep {
    pub name: String,
    pub path: String,
    #[serde(default)]
    pub features: Vec<String>,
    #[serde(default)]
    pub default_features: Option<bool>,
}

#[derive(Debug, Clone, Deserialize, Serialize)]
pub struct MiriBatchRequest {
    #[serde(default)]
    pub target_crate: Option<TargetCrateDep>,
    #[serde(default)]
    pub extra_deps: BTreeMap<String, String>,
    #[serde(default)]
    pub shared_target_dir: Option<String>,
    #[serde(default = "default_edition")]
    pub edition: String,
    #[serde(default)]
    pub offline: bool,
    pub probes: Vec<MiriProbeSpec>,
}

fn default_edition() -> String {
    "2024".to_string()
}

#[derive(Debug, Clone, Deserialize, Serialize)]
pub struct MiriProbeSpec {
    pub case_id: String,
    /// `"positive_baseline"` | `"negative_witness"` | `"discharge_falsification"` | `"audit_witness"`.
    pub probe_kind: String,
    #[serde(default)]
    pub obligation_id: Option<String>,
    #[serde(default)]
    pub predicate_id: Option<String>,
    #[serde(default)]
    pub target_rule_id: Option<String>,
    /// `"pass"` or `"ub"`.
    pub expected_outcome: String,
    /// Complete Rust test file contents (typically containing `#[test] fn ...()`).
    pub harness_code: String,
    #[serde(default)]
    pub check_tree_borrows: bool,
    #[serde(default)]
    pub check_ctfe: bool,
    #[serde(default)]
    pub extra_miriflags: Vec<String>,
    #[serde(default)]
    pub target_api_symbol: Option<String>,
    #[serde(default)]
    pub disable_debug_assertions: bool,
}

#[derive(Debug, Clone, Serialize)]
pub struct MiriBatchReport {
    pub total_probes: usize,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub baseline_gate_passed: Option<bool>,
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub warnings: Vec<String>,
    pub summary: MiriBatchSummary,
    pub verdicts: Vec<MiriProbeVerdict>,
}

#[derive(Debug, Clone, Default, Serialize)]
pub struct MiriBatchSummary {
    pub baseline_passed: usize,
    pub baseline_failed: usize,
    pub verified_ub_witnesses: usize,
    pub refuted_by_miri: usize,
    pub discharges_confirmed: usize,
    pub discharges_falsified_demoted: usize,
    pub audit_confirmed_defects: usize,
    pub audit_refuted_fps: usize,
    pub unresolved_or_inconclusive: usize,
}

#[derive(Debug, Clone, Serialize)]
pub struct MiriProbeVerdict {
    pub case_id: String,
    pub probe_kind: String,
    pub obligation_id: Option<String>,
    pub predicate_id: Option<String>,
    pub target_rule_id: Option<String>,
    pub expected_outcome: String,
    pub stacked_borrows: MiriRunResult,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub no_debug_assert_retry: Option<MiriRunResult>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub tree_borrows: Option<MiriRunResult>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub ctfe_check: Option<CtfeRunResult>,
    pub stage3_verdict: String,
    pub demote_discharge_to_residual: bool,
    pub rationale: String,
}

#[derive(Debug, Clone, Serialize)]
pub struct MiriRunResult {
    pub memory_model: String,
    pub status: String,
    pub ub_kind: Option<String>,
    pub matched_rule_family: bool,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub target_crate_in_backtrace: Option<bool>,
    pub duration_ms: u64,
    pub exit_code: Option<i32>,
    pub diagnostic_excerpt: String,
}

#[derive(Debug, Clone, Serialize)]
pub struct CtfeRunResult {
    pub status: String,
    pub ctfe_ub_or_eval_error: bool,
    pub duration_ms: u64,
    pub diagnostic_excerpt: String,
}

/// CLI entry point for `cargo rapx agent verify-miri`.
pub fn run_cli(args: &VerifyMiriArgs) {
    let raw = match fs::read_to_string(&args.request) {
        Ok(s) => s,
        Err(err) => {
            rap_error!(
                "Failed to read Miri request file `{}`: {err}",
                args.request.display()
            );
            std::process::exit(1);
        }
    };

    // Accept either a `MiriBatchRequest` or a single `MiriProbeSpec`.
    let batch: MiriBatchRequest = match serde_json::from_str::<MiriBatchRequest>(&raw) {
        Ok(b) => b,
        Err(batch_err) => match serde_json::from_str::<MiriProbeSpec>(&raw) {
            Ok(single) => MiriBatchRequest {
                target_crate: None,
                extra_deps: BTreeMap::new(),
                shared_target_dir: None,
                edition: default_edition(),
                offline: false,
                probes: vec![single],
            },
            Err(single_err) => {
                rap_error!(
                    "Failed to parse `{}` as MiriBatchRequest ({batch_err}) or MiriProbeSpec ({single_err})",
                    args.request.display()
                );
                std::process::exit(1);
            }
        },
    };

    let report = execute_batch(&batch, Duration::from_secs(args.timeout_secs));
    let json = serde_json::to_string_pretty(&report).expect("serialize MiriBatchReport");
    match &args.output {
        Some(path) => {
            if let Some(parent) = path.parent()
                && !parent.as_os_str().is_empty()
                && let Err(err) = fs::create_dir_all(parent)
            {
                rap_error!(
                    "Failed to create parent directory `{}`: {err}",
                    parent.display()
                );
                std::process::exit(1);
            }
            if let Err(err) = fs::write(path, &json) {
                rap_error!("Failed to write verdict JSON to `{}`: {err}", path.display());
                std::process::exit(1);
            }
            rap_info!(
                "Wrote {} Miri Oracle verdict(s) to `{}`.",
                report.total_probes,
                path.display()
            );
        }
        None => {
            println!("{json}");
        }
    }
}

/// Execute all probes in `batch` inside an isolated temporary Cargo harness crate.
pub fn execute_batch(batch: &MiriBatchRequest, timeout: Duration) -> MiriBatchReport {
    let stamp = SystemTime::now()
        .duration_since(UNIX_EPOCH)
        .map(|d| d.as_nanos())
        .unwrap_or(0);
    let temp_root = std::env::temp_dir().join(format!(
        "rapx_miri_oracle_{}_{}",
        std::process::id(),
        stamp
    ));
    let src_dir = temp_root.join("src");
    let tests_dir = temp_root.join("tests");
    let _ = fs::create_dir_all(&src_dir);
    let _ = fs::create_dir_all(&tests_dir);

    let cargo_toml = render_harness_cargo_toml(batch);
    let _ = fs::write(temp_root.join("Cargo.toml"), cargo_toml);
    let _ = fs::write(src_dir.join("lib.rs"), "// RAPx Stage III Miri Oracle harness\n");

    let target_dir = batch
        .shared_target_dir
        .as_ref()
        .map(PathBuf::from)
        .unwrap_or_else(|| temp_root.join("target"));

    let mut verdicts = Vec::with_capacity(batch.probes.len());
    let mut summary = MiriBatchSummary::default();
    let target_crate_name = batch.target_crate.as_ref().map(|c| c.name.as_str());

    for (idx, probe) in batch.probes.iter().enumerate() {
        let test_name = format!("probe_{idx:03}_{}", sanitize_ident(&probe.case_id));
        let test_file = tests_dir.join(format!("{test_name}.rs"));
        let _ = fs::write(&test_file, &probe.harness_code);

        // 1. Default Stacked Borrows Miri run.
        let sb_run = run_single_miri(
            &temp_root,
            &target_dir,
            &test_name,
            "stacked_borrows",
            probe.target_rule_id.as_deref(),
            &probe.extra_miriflags,
            batch.offline,
            probe.disable_debug_assertions,
            target_crate_name,
            probe.target_api_symbol.as_deref(),
            timeout,
        );

        // 1b. Auto-retry with `-Cdebug-assertions=off` when a witness/falsification
        //     probe hits a panic (separating `debug_assert!`-masked UB from real `assert!`).
        let no_debug_assert_retry = if !probe.disable_debug_assertions
            && sb_run.status == "panic"
            && matches!(
                probe.probe_kind.as_str(),
                "negative_witness" | "audit_witness" | "discharge_falsification"
            ) {
            Some(run_single_miri(
                &temp_root,
                &target_dir,
                &test_name,
                "stacked_borrows_no_debug_assert",
                probe.target_rule_id.as_deref(),
                &probe.extra_miriflags,
                batch.offline,
                true,
                target_crate_name,
                probe.target_api_symbol.as_deref(),
                timeout,
            ))
        } else {
            None
        };

        let effective_sb = no_debug_assert_retry.as_ref().unwrap_or(&sb_run);

        // 2. Targeted Tree Borrows cross-check:
        //    - explicitly requested (`probe.check_tree_borrows`), OR
        //    - aliasing rule (`C1.4`/`C1.5`/`C1.6`/`C5.*`) or `alias_*` predicate, OR
        //    - Stacked Borrows reported `aliasing_stacked_borrows` (to avoid SB-only FPs).
        let needs_tb = effective_sb.status != "compile_error"
            && effective_sb.status != "no_tests_executed"
            && (is_aliasing_probe(probe)
                || effective_sb.ub_kind.as_deref() == Some("aliasing_stacked_borrows"));

        let tb_run = if needs_tb {
            let mut tb_flags = probe.extra_miriflags.clone();
            if !tb_flags.iter().any(|f| f.contains("tree-borrows")) {
                tb_flags.push("-Zmiri-tree-borrows".to_string());
            }
            let tb_disable_debug =
                probe.disable_debug_assertions || no_debug_assert_retry.is_some();
            Some(run_single_miri(
                &temp_root,
                &target_dir,
                &test_name,
                "tree_borrows",
                probe.target_rule_id.as_deref(),
                &tb_flags,
                batch.offline,
                tb_disable_debug,
                target_crate_name,
                probe.target_api_symbol.as_deref(),
                timeout,
            ))
        } else {
            None
        };

        // 3. Optional CTFE (`const fn` / `C3.3_ConstProvenance`) compile-time check.
        let ctfe_run = if probe.check_ctfe
            || probe
                .target_rule_id
                .as_deref()
                .is_some_and(|r| r.starts_with("C3.3"))
        {
            Some(run_ctfe_check(
                &temp_root,
                &target_dir,
                &test_name,
                batch.offline,
                timeout,
            ))
        } else {
            None
        };

        let verdict = synthesize_verdict(probe, sb_run, no_debug_assert_retry, tb_run, ctfe_run);
        update_summary(&mut summary, &verdict);
        verdicts.push(verdict);

        // Remove the test file so subsequent probes don't fail compilation because of an earlier probe.
        let _ = fs::remove_file(&test_file);
    }

    // Clean up temporary harness crate (keep shared_target_dir intact if caller supplied one).
    let _ = fs::remove_dir_all(&temp_root);

    let has_baseline = summary.baseline_passed + summary.baseline_failed > 0;
    let baseline_gate_passed = if has_baseline {
        Some(summary.baseline_failed == 0)
    } else {
        None
    };
    let mut warnings = Vec::new();
    if baseline_gate_passed == Some(false) {
        warnings.push(
            "One or more positive_baseline probes failed; witness and falsification verdicts in this batch MUST NOT be trusted until the baseline harness passes.".to_string(),
        );
    }

    MiriBatchReport {
        total_probes: verdicts.len(),
        baseline_gate_passed,
        warnings,
        summary,
        verdicts,
    }
}

fn render_harness_cargo_toml(batch: &MiriBatchRequest) -> String {
    let mut toml = format!(
        "[package]\nname = \"rapx_miri_harness\"\nversion = \"0.1.0\"\nedition = \"{}\"\n\n[dependencies]\n",
        batch.edition
    );
    if let Some(dep) = &batch.target_crate {
        let escaped_path = dep.path.replace('\\', "/");
        let mut parts = vec![format!("path = \"{escaped_path}\"")];
        if let Some(df) = dep.default_features {
            parts.push(format!("default-features = {df}"));
        }
        if !dep.features.is_empty() {
            let feats: Vec<String> = dep.features.iter().map(|f| format!("\"{f}\"")).collect();
            parts.push(format!("features = [{}]", feats.join(", ")));
        }
        toml.push_str(&format!("{} = {{ {} }}\n", dep.name, parts.join(", ")));
    }
    for (k, v) in &batch.extra_deps {
        if v.trim_start().starts_with('{') {
            toml.push_str(&format!("{k} = {v}\n"));
        } else {
            toml.push_str(&format!("{k} = \"{v}\"\n"));
        }
    }
    toml
}

#[allow(clippy::too_many_arguments)]
fn run_single_miri(
    manifest_dir: &Path,
    target_dir: &Path,
    test_name: &str,
    memory_model: &str,
    target_rule_id: Option<&str>,
    extra_miriflags: &[String],
    offline: bool,
    disable_debug_assertions: bool,
    target_crate_name: Option<&str>,
    target_api_symbol: Option<&str>,
    timeout: Duration,
) -> MiriRunResult {
    let mut cmd = Command::new("cargo");
    cmd.arg("+nightly")
        .arg("miri")
        .arg("test")
        .arg("--test")
        .arg(test_name)
        .arg("--target-dir")
        .arg(target_dir);
    if disable_debug_assertions {
        // Note: `cargo +nightly miri test` ignores `-Cdebug-assertions=off` in `MIRIFLAGS`;
        // `--release` reliably disables `debug_assert!` and default `-Zub-checks` in both
        // the harness and path dependencies while preserving full Miri UB checking.
        cmd.arg("--release");
    }
    if offline {
        cmd.arg("--offline");
    }
    cmd.current_dir(manifest_dir)
        .env("CARGO_TERM_COLOR", "never");

    // Strict deterministic env isolation: prevent host wrapper or MIRI/RUST flags leaking in.
    cmd.env_remove("RUSTC_WRAPPER");
    cmd.env_remove("RUSTC_WORKSPACE_WRAPPER");
    cmd.env_remove("RAPXFLAGS");
    cmd.env_remove("MIRIFLAGS");
    cmd.env_remove("RUSTFLAGS");

    if !extra_miriflags.is_empty() {
        cmd.env("MIRIFLAGS", extra_miriflags.join(" "));
    }

    let start = Instant::now();
    let (timed_out, exit_code, combined) = run_command_with_timeout(cmd, timeout);
    let duration_ms = start.elapsed().as_millis() as u64;

    if timed_out {
        return MiriRunResult {
            memory_model: memory_model.to_string(),
            status: "timeout".to_string(),
            ub_kind: None,
            matched_rule_family: false,
            target_crate_in_backtrace: None,
            duration_ms,
            exit_code: None,
            diagnostic_excerpt: format!(
                "Miri execution exceeded timeout of {}s.",
                timeout.as_secs()
            ),
        };
    }

    classify_miri_output(
        memory_model,
        exit_code,
        &combined,
        target_rule_id,
        target_crate_name,
        target_api_symbol,
        duration_ms,
    )
}

fn run_ctfe_check(
    manifest_dir: &Path,
    target_dir: &Path,
    test_name: &str,
    offline: bool,
    timeout: Duration,
) -> CtfeRunResult {
    let mut cmd = Command::new("cargo");
    cmd.arg("+nightly")
        .arg("check")
        .arg("--test")
        .arg(test_name)
        .arg("--target-dir")
        .arg(target_dir);
    if offline {
        cmd.arg("--offline");
    }
    cmd.current_dir(manifest_dir)
        .env("CARGO_TERM_COLOR", "never");
    cmd.env_remove("RUSTC_WRAPPER");
    cmd.env_remove("RUSTC_WORKSPACE_WRAPPER");
    cmd.env_remove("RAPXFLAGS");
    cmd.env_remove("MIRIFLAGS");
    cmd.env_remove("RUSTFLAGS");

    let start = Instant::now();
    let (timed_out, exit_code, combined) = run_command_with_timeout(cmd, timeout);
    let duration_ms = start.elapsed().as_millis() as u64;

    if timed_out {
        return CtfeRunResult {
            status: "timeout".to_string(),
            ctfe_ub_or_eval_error: false,
            duration_ms,
            diagnostic_excerpt: "CTFE cargo check timed out.".to_string(),
        };
    }

    let lower = combined.to_ascii_lowercase();
    let ctfe_err = exit_code != Some(0)
        && (lower.contains("error[e0080]")
            || lower.contains("evaluation panicked")
            || lower.contains("unable to turn pointer into integer")
            || lower.contains("undefined behavior")
            || lower.contains("provenance"));

    CtfeRunResult {
        status: if exit_code == Some(0) {
            "pass".to_string()
        } else if ctfe_err {
            "ctfe_error".to_string()
        } else {
            "compile_error".to_string()
        },
        ctfe_ub_or_eval_error: ctfe_err,
        duration_ms,
        diagnostic_excerpt: extract_diagnostic_excerpt(&combined),
    }
}

fn run_command_with_timeout(mut cmd: Command, timeout: Duration) -> (bool, Option<i32>, String) {
    cmd.stdout(Stdio::piped()).stderr(Stdio::piped());
    let mut child = match cmd.spawn() {
        Ok(c) => c,
        Err(err) => return (false, None, format!("Failed to spawn process: {err}")),
    };

    let mut stdout_pipe = child.stdout.take();
    let mut stderr_pipe = child.stderr.take();

    let out_handle = thread::spawn(move || {
        let mut buf = String::new();
        if let Some(ref mut r) = stdout_pipe {
            let _ = r.read_to_string(&mut buf);
        }
        buf
    });
    let err_handle = thread::spawn(move || {
        let mut buf = String::new();
        if let Some(ref mut r) = stderr_pipe {
            let _ = r.read_to_string(&mut buf);
        }
        buf
    });

    let start = Instant::now();
    let mut timed_out = false;
    let status = loop {
        match child.try_wait() {
            Ok(Some(st)) => break Some(st),
            Ok(None) => {
                if start.elapsed() >= timeout {
                    timed_out = true;
                    let _ = child.kill();
                    let _ = child.wait();
                    break None;
                }
                thread::sleep(Duration::from_millis(50));
            }
            Err(_) => break None,
        }
    };

    let stdout_str = out_handle.join().unwrap_or_default();
    let stderr_str = err_handle.join().unwrap_or_default();
    let combined = format!("{stdout_str}\n{stderr_str}");
    (timed_out, status.and_then(|s| s.code()), combined)
}

/// Return `true` iff Miri actually executed at least one test (`>= 1 passed` or `running N test(s)` with `N >= 1`).
fn miri_ran_at_least_one_test(output: &str) -> bool {
    for line in output.lines() {
        let lower = line.to_ascii_lowercase();
        if lower.contains("test result: ok.") {
            let tokens: Vec<&str> = lower.split_whitespace().collect();
            for win in tokens.windows(2) {
                if win[1].starts_with("passed")
                    && let Ok(n) = win[0].parse::<usize>()
                {
                    if n >= 1 {
                        return true;
                    }
                }
            }
        }
    }
    for line in output.lines() {
        let lower = line.trim().to_ascii_lowercase();
        if let Some(rest) = lower.strip_prefix("running ") {
            let tokens: Vec<&str> = rest.split_whitespace().collect();
            if tokens.len() >= 2
                && tokens[1].starts_with("test")
                && let Ok(n) = tokens[0].parse::<usize>()
                && n >= 1
            {
                return true;
            }
        }
    }
    false
}

/// Check whether the Miri UB diagnostic backtrace passes through `target_crate_name`
/// or `target_api_symbol` (ignoring source-code snippet lines prefixed with `|`).
fn compute_target_crate_in_backtrace(
    output: &str,
    target_crate_name: Option<&str>,
    target_api_symbol: Option<&str>,
) -> Option<bool> {
    if target_crate_name.is_none() && target_api_symbol.is_none() {
        return None;
    }
    let lower_all = output.to_ascii_lowercase();
    let Some(ub_pos) = lower_all.find("undefined behavior:") else {
        return Some(false);
    };
    let tail = &output[ub_pos..];

    // Prefer structured stack-frame lines (`note: inside ...` / `BACKTRACE:` lines);
    // ignore Rust source snippet echo lines containing `|` so `stage3_miri_smoke::foo(*null())`
    // does not falsely attribute a harness-only UB to the target crate.
    let mut frame_lines: Vec<String> = Vec::new();
    for line in tail.lines() {
        let trimmed = line.trim();
        if trimmed.is_empty() {
            continue;
        }
        let is_source_echo = trimmed.starts_with('|')
            || trimmed.split_once(" |").is_some_and(|(lhs, _)| {
                !lhs.is_empty() && lhs.chars().all(|c| c.is_ascii_digit())
            });
        if !is_source_echo {
            frame_lines.push(trimmed.to_ascii_lowercase());
        }
    }
    let bt_lower = frame_lines.join("\n");

    let crate_match = target_crate_name.is_some_and(|name| {
        let ident = name.replace('-', "_").to_ascii_lowercase();
        let raw = name.to_ascii_lowercase();
        bt_lower.contains(&format!("{ident}::"))
            || bt_lower.contains(&format!("inside `{ident}"))
            || bt_lower.contains(&format!("/{raw}/"))
            || bt_lower.contains(&format!("\\{raw}\\"))
            || bt_lower.contains(&format!("/{ident}/"))
            || bt_lower.contains(&format!("\\{ident}\\"))
    });
    let sym_match = target_api_symbol.is_some_and(|sym| {
        let sym_l = sym.to_ascii_lowercase();
        if bt_lower.contains(&sym_l) {
            return true;
        }
        if let Some(short) = sym_l.rsplit("::").next()
            && !short.is_empty()
        {
            return bt_lower.contains(&format!("::{short}"))
                || bt_lower.contains(&format!("`{short}"));
        }
        false
    });

    if let Some(_sym) = target_api_symbol {
        Some(sym_match || crate_match)
    } else {
        Some(crate_match)
    }
}

/// Classify raw `cargo +nightly miri test` output into a structured `MiriRunResult`.
pub fn classify_miri_output(
    memory_model: &str,
    exit_code: Option<i32>,
    output: &str,
    target_rule_id: Option<&str>,
    target_crate_name: Option<&str>,
    target_api_symbol: Option<&str>,
    duration_ms: u64,
) -> MiriRunResult {
    let lower = output.to_ascii_lowercase();
    let excerpt = extract_diagnostic_excerpt(output);

    if exit_code == Some(0) {
        if !miri_ran_at_least_one_test(output) {
            return MiriRunResult {
                memory_model: memory_model.to_string(),
                status: "no_tests_executed".to_string(),
                ub_kind: None,
                matched_rule_family: false,
                target_crate_in_backtrace: None,
                duration_ms,
                exit_code,
                diagnostic_excerpt: if excerpt.is_empty() {
                    "Miri exited 0 without executing any `#[test]` functions (0 passed).".to_string()
                } else {
                    excerpt
                },
            };
        }
        return MiriRunResult {
            memory_model: memory_model.to_string(),
            status: "pass".to_string(),
            ub_kind: None,
            matched_rule_family: false,
            target_crate_in_backtrace: None,
            duration_ms,
            exit_code,
            diagnostic_excerpt: excerpt,
        };
    }

    // 1. Explicit Miri Undefined Behavior detection (MUST check before generic panic/error).
    if lower.contains("undefined behavior:") {
        // Extract the `Undefined Behavior: ...` headline (excluding backtrace function names
        // like `unchecked_u8_to_bool` that could otherwise skew keyword classification).
        let ub_headline = output
            .lines()
            .find(|l| l.to_ascii_lowercase().contains("undefined behavior:"))
            .map(|l| l.to_ascii_lowercase())
            .unwrap_or_else(|| lower.clone());
        let ub_kind = classify_ub_kind(&ub_headline);
        let matched = ub_kind_matches_rule(ub_kind, target_rule_id);
        let target_in_bt =
            compute_target_crate_in_backtrace(output, target_crate_name, target_api_symbol);
        return MiriRunResult {
            memory_model: memory_model.to_string(),
            status: "ub_detected".to_string(),
            ub_kind: Some(ub_kind.to_string()),
            matched_rule_family: matched,
            target_crate_in_backtrace: target_in_bt,
            duration_ms,
            exit_code,
            diagnostic_excerpt: excerpt,
        };
    }

    // 2. Unsupported Miri operation (e.g. FFI, inline asm, isolation blocker).
    if lower.contains("unsupported operation:")
        || lower.contains("can't call foreign function")
        || lower.contains("inline assembly is not supported")
    {
        return MiriRunResult {
            memory_model: memory_model.to_string(),
            status: "unsupported_miri_op".to_string(),
            ub_kind: None,
            matched_rule_family: false,
            target_crate_in_backtrace: None,
            duration_ms,
            exit_code,
            diagnostic_excerpt: excerpt,
        };
    }

    // 3. Compilation error (harness failed to compile before Miri even ran).
    if lower.contains("could not compile `")
        || lower.contains("error[e")
        || lower.contains("error: aborting due to")
    {
        return MiriRunResult {
            memory_model: memory_model.to_string(),
            status: "compile_error".to_string(),
            ub_kind: None,
            matched_rule_family: false,
            target_crate_in_backtrace: None,
            duration_ms,
            exit_code,
            diagnostic_excerpt: excerpt,
        };
    }

    // 4. Safe runtime panic / assertion failure (NOT UB!).
    if lower.contains("panicked at") || lower.contains("assertion") {
        return MiriRunResult {
            memory_model: memory_model.to_string(),
            status: "panic".to_string(),
            ub_kind: None,
            matched_rule_family: false,
            target_crate_in_backtrace: None,
            duration_ms,
            exit_code,
            diagnostic_excerpt: excerpt,
        };
    }

    MiriRunResult {
        memory_model: memory_model.to_string(),
        status: "other_error".to_string(),
        ub_kind: None,
        matched_rule_family: false,
        target_crate_in_backtrace: None,
        duration_ms,
        exit_code,
        diagnostic_excerpt: excerpt,
    }
}

fn classify_ub_kind(lower: &str) -> &'static str {
    if lower.contains("data race") {
        "data_race"
    } else if lower.contains("tree borrows") {
        "aliasing_tree_borrows"
    } else if lower.contains("stacked borrows")
        || lower.contains("does not exist in the borrow stack")
        || lower.contains("only grants sharedread")
        || lower.contains("retag")
    {
        "aliasing_stacked_borrows"
    } else if lower.contains("uninitialized") {
        "uninit_memory"
    } else if lower.contains("overlap") {
        "overlapping_copy"
    } else if lower.contains("misaligned") || lower.contains("alignment") {
        "misaligned"
    } else if lower.contains("null pointer") || lower.contains("dereferencing pointer failed: 0x0") {
        "null_pointer"
    } else if lower.contains("out-of-bounds")
        || lower.contains("in-bounds")
        || lower.contains("dangling")
        || lower.contains("has been freed")
        || lower.contains("pointer to alloc")
        || lower.contains("pointer arithmetic failed")
    {
        "dangling_or_out_of_bounds"
    } else if lower.contains("deallocating")
        || lower.contains("incorrect layout")
        || lower.contains("allocating memory")
    {
        "allocator_mismatch"
    } else if lower.contains("entering unreachable code")
        || lower.contains("assumption failed")
        || lower.contains("overflow")
        || lower.contains("exact_div")
        || lower.contains("unchecked")
    {
        "unreachable_or_assume"
    } else if lower.contains("target feature") || lower.contains("calling a function with") {
        "abi_or_target_feature"
    } else if lower.contains("constructing invalid value") || lower.contains("invalid value") {
        "invalid_value"
    } else {
        "other_ub"
    }
}

fn ub_kind_matches_rule(ub_kind: &str, target_rule_id: Option<&str>) -> bool {
    let Some(rule) = target_rule_id else {
        return true;
    };
    match rule {
        r if r.starts_with("C1.") || r.starts_with("F1_") => matches!(
            ub_kind,
            "null_pointer"
                | "dangling_or_out_of_bounds"
                | "misaligned"
                | "uninit_memory"
                | "invalid_value"
                | "aliasing_stacked_borrows"
                | "aliasing_tree_borrows"
                | "overlapping_copy"
                | "data_race"
        ),
        r if r.starts_with("C2.") || r.starts_with("F2_") => matches!(
            ub_kind,
            "null_pointer"
                | "dangling_or_out_of_bounds"
                | "misaligned"
                | "uninit_memory"
                | "invalid_value"
                | "aliasing_stacked_borrows"
                | "aliasing_tree_borrows"
        ),
        r if r.starts_with("C3.") || r.starts_with("F3_") => matches!(
            ub_kind,
            "uninit_memory" | "invalid_value" | "dangling_or_out_of_bounds"
        ),
        r if r.starts_with("C4.") || r.starts_with("F4_") => matches!(
            ub_kind,
            "allocator_mismatch"
                | "dangling_or_out_of_bounds"
                | "misaligned"
                | "uninit_memory"
                | "invalid_value"
                | "aliasing_stacked_borrows"
                | "aliasing_tree_borrows"
        ),
        r if r.starts_with("C5.") || r.starts_with("F5_") => matches!(
            ub_kind,
            "data_race" | "aliasing_stacked_borrows" | "aliasing_tree_borrows"
        ),
        r if r.starts_with("C6.1") => matches!(
            ub_kind,
            "unreachable_or_assume" | "dangling_or_out_of_bounds" | "invalid_value"
        ),
        r if r.starts_with("C6.2") => matches!(ub_kind, "abi_or_target_feature" | "invalid_value"),
        // C7.* type/trait invariants can manifest as any downstream UB when broken.
        r if r.starts_with("C7.") || r.starts_with("F7_") => true,
        _ => true,
    }
}

/// Synthesize a unified Stage III verdict from Stacked Borrows, optional
/// `-Cdebug-assertions=off` retry, optional Tree Borrows, and optional CTFE check results.
pub fn synthesize_verdict(
    probe: &MiriProbeSpec,
    sb: MiriRunResult,
    no_debug_assert_retry: Option<MiriRunResult>,
    tb: Option<MiriRunResult>,
    ctfe: Option<CtfeRunResult>,
) -> MiriProbeVerdict {
    let retried_no_debug = no_debug_assert_retry.is_some();
    let eff_sb = no_debug_assert_retry.as_ref().unwrap_or(&sb);

    let sb_ub = eff_sb.status == "ub_detected";
    let tb_ub = tb.as_ref().is_some_and(|r| r.status == "ub_detected");
    let ctfe_ub = ctfe.as_ref().is_some_and(|r| r.ctfe_ub_or_eval_error);
    let any_ub = sb_ub || tb_ub || ctfe_ub;

    let sb_only_aliasing_ub = sb_ub
        && eff_sb.ub_kind.as_deref() == Some("aliasing_stacked_borrows")
        && tb.as_ref().is_some_and(|r| r.status == "pass")
        && !ctfe_ub;

    let matched_family = (sb_ub && eff_sb.matched_rule_family)
        || (tb_ub && tb.as_ref().is_some_and(|r| r.matched_rule_family))
        || ctfe_ub;

    let ub_attributed_to_target = ctfe_ub
        || (sb_ub && eff_sb.target_crate_in_backtrace != Some(false))
        || (tb_ub && tb.as_ref().is_some_and(|r| r.target_crate_in_backtrace != Some(false)));

    let is_env_err = |st: &str| {
        matches!(
            st,
            "compile_error" | "unsupported_miri_op" | "timeout" | "no_tests_executed" | "other_error"
        )
    };
    let any_compile_or_env_err =
        is_env_err(&eff_sb.status) || tb.as_ref().is_some_and(|r| is_env_err(&r.status));
    let any_panic =
        eff_sb.status == "panic" || tb.as_ref().is_some_and(|r| r.status == "panic");

    let retry_note = if retried_no_debug {
        " (revealed after retrying with `--release` past a `debug_assert!` panic)"
    } else {
        ""
    };

    let (stage3_verdict, demote, rationale) = match probe.probe_kind.as_str() {
        "positive_baseline" => {
            if eff_sb.status == "pass" && tb.as_ref().is_none_or(|r| r.status == "pass") {
                (
                    "Baseline_Passed".to_string(),
                    false,
                    "Contract-compliant positive baseline executed cleanly under Miri.".to_string(),
                )
            } else if any_ub {
                (
                    "Baseline_Failed_UB".to_string(),
                    false,
                    "Positive baseline unexpectedly triggered UB under Miri (contract may be incomplete or harness invalid).".to_string(),
                )
            } else {
                (
                    "Baseline_Failed_Compile_Or_Panic".to_string(),
                    false,
                    format!(
                        "Positive baseline did not complete cleanly (status=`{}`).",
                        eff_sb.status
                    ),
                )
            }
        }
        "negative_witness" => {
            if any_ub {
                if !ub_attributed_to_target {
                    (
                        "Probe_UB_In_Harness_Or_Different_Family".to_string(),
                        false,
                        "UB occurred outside the target crate/API backtrace (likely a harness setup bug); fix harness and re-run.".to_string(),
                    )
                } else if !matched_family {
                    (
                        "Verified_UB_Witness_Different_Family".to_string(),
                        false,
                        format!(
                            "Negative witness triggered UB under Miri{retry_note}, though under a different UB family than target_rule_id; inspect harness setup."
                        ),
                    )
                } else if sb_only_aliasing_ub {
                    (
                        "Verified_UB_Witness_SB_Only".to_string(),
                        false,
                        format!(
                            "Stacked Borrows reported aliasing UB{retry_note}, but Tree Borrows passed; classify as SB-only aliasing sensitivity pending human review."
                        ),
                    )
                } else {
                    (
                        "Verified_UB_Witness".to_string(),
                        false,
                        format!(
                            "Negative witness reproduced matching UB under Miri{retry_note}, confirming necessity of this residual predicate."
                        ),
                    )
                }
            } else if any_panic {
                (
                    "Unverified_Panic_Or_Assert".to_string(),
                    false,
                    "Probe panicked even with `--release` (real `assert!`/E4 non-UB panic or harness setup panic); NOT classified as UB and NOT refuted without review.".to_string(),
                )
            } else if any_compile_or_env_err {
                (
                    "Unverified_Unsupported_Or_Compile".to_string(),
                    false,
                    format!(
                        "Miri could not conclusively evaluate negative witness (status=`{}`). Keep residual conservatively.",
                        eff_sb.status
                    ),
                )
            } else {
                (
                    "Refuted_By_Miri".to_string(),
                    false,
                    format!(
                        "Violating predicate did NOT trigger UB under Miri (status=`{}`); verify whether condition is over-restrictive or requires multi-threaded/generic witness.",
                        eff_sb.status
                    ),
                )
            }
        }
        "discharge_falsification" => {
            if any_ub {
                if !ub_attributed_to_target || !matched_family {
                    (
                        "Probe_UB_In_Harness_Or_Different_Family".to_string(),
                        false,
                        "Falsification probe triggered UB outside the target crate/API backtrace or in a different UB family; NOT demoting Stage II discharge.".to_string(),
                    )
                } else if sb_only_aliasing_ub {
                    (
                        "Probe_SB_Only_Aliasing".to_string(),
                        false,
                        "Stacked Borrows reported aliasing UB, but Tree Borrows passed; NOT automatically demoting Stage II discharge pending aliasing model review.".to_string(),
                    )
                } else {
                    (
                        "Discharge_Falsified_Demote_To_Residual".to_string(),
                        true,
                        format!(
                            "Falsification probe of ¬d_j reproduced matching UB under Miri{retry_note}! Automatically demoting Stage II Discharged predicate back to Residual."
                        ),
                    )
                }
            } else if any_panic || any_compile_or_env_err {
                (
                    "Probe_Inconclusive".to_string(),
                    false,
                    format!(
                        "Discharge falsification probe did not run cleanly (status=`{}`); NOT treating as Discharge_Confirmed.",
                        eff_sb.status
                    ),
                )
            } else {
                (
                    "Discharge_Confirmed".to_string(),
                    false,
                    "Falsification probe of ¬d_j ran cleanly without UB under Miri, corroborating Stage II discharge.".to_string(),
                )
            }
        }
        "audit_witness" => {
            if any_ub {
                if !ub_attributed_to_target || !matched_family {
                    (
                        "Probe_UB_In_Harness_Or_Different_Family".to_string(),
                        false,
                        "Audit witness triggered UB outside the target crate/API backtrace or in a different UB family; fix harness before reporting as Confirmed_Defect.".to_string(),
                    )
                } else if sb_only_aliasing_ub {
                    (
                        "Unresolved_SB_Only_Aliasing".to_string(),
                        false,
                        format!(
                            "Stacked Borrows reported aliasing UB{retry_note}, but Tree Borrows passed; retain for human review instead of reporting as a confirmed defect."
                        ),
                    )
                } else {
                    (
                        "Confirmed_Defect".to_string(),
                        false,
                        format!(
                            "Call obeying existing `# Safety` (`Contract D`) reproduced matching UB under Miri{retry_note} (`D(x) && !S(x)`)."
                        ),
                    )
                }
            } else if any_panic {
                (
                    "Unverified_Panic_Or_Assert".to_string(),
                    false,
                    "Audit witness panicked even with `--release` (real `assert!`/E4 non-UB panic or harness panic); NOT classified as UB and NOT filtered as Refuted_False_Positive.".to_string(),
                )
            } else if any_compile_or_env_err {
                (
                    "Unresolved_Static_Concern".to_string(),
                    false,
                    format!(
                        "Audit witness could not be executed cleanly by Miri (status=`{}`); retain in Unresolved_Static_Concern for human review.",
                        eff_sb.status
                    ),
                )
            } else {
                (
                    "Refuted_False_Positive".to_string(),
                    false,
                    format!(
                        "Audit witness did not trigger UB under Miri (status=`{}`); candidate defect filtered as Refuted_False_Positive.",
                        eff_sb.status
                    ),
                )
            }
        }
        _ => (
            "Unverified_Unsupported_Or_Compile".to_string(),
            false,
            format!("Unknown probe_kind `{}`.", probe.probe_kind),
        ),
    };

    MiriProbeVerdict {
        case_id: probe.case_id.clone(),
        probe_kind: probe.probe_kind.clone(),
        obligation_id: probe.obligation_id.clone(),
        predicate_id: probe.predicate_id.clone(),
        target_rule_id: probe.target_rule_id.clone(),
        expected_outcome: probe.expected_outcome.clone(),
        stacked_borrows: sb,
        no_debug_assert_retry,
        tree_borrows: tb,
        ctfe_check: ctfe,
        stage3_verdict,
        demote_discharge_to_residual: demote,
        rationale,
    }
}

fn update_summary(summary: &mut MiriBatchSummary, v: &MiriProbeVerdict) {
    match v.stage3_verdict.as_str() {
        "Baseline_Passed" => summary.baseline_passed += 1,
        "Baseline_Failed_UB" | "Baseline_Failed_Compile_Or_Panic" => summary.baseline_failed += 1,
        "Verified_UB_Witness" | "Verified_UB_Witness_Different_Family" => {
            summary.verified_ub_witnesses += 1
        }
        "Refuted_By_Miri" => summary.refuted_by_miri += 1,
        "Discharge_Confirmed" => summary.discharges_confirmed += 1,
        "Discharge_Falsified_Demote_To_Residual" => summary.discharges_falsified_demoted += 1,
        "Confirmed_Defect" => summary.audit_confirmed_defects += 1,
        "Refuted_False_Positive" => summary.audit_refuted_fps += 1,
        _ => summary.unresolved_or_inconclusive += 1,
    }
}

fn is_aliasing_rule(rule_id: Option<&str>) -> bool {
    rule_id.is_some_and(|r| {
        r.starts_with("C1.4")
            || r.starts_with("C1.5")
            || r.starts_with("C1.6")
            || r.starts_with("C5.")
    })
}

fn is_aliasing_probe(probe: &MiriProbeSpec) -> bool {
    probe.check_tree_borrows
        || is_aliasing_rule(probe.target_rule_id.as_deref())
        || probe
            .predicate_id
            .as_deref()
            .is_some_and(|p| p.starts_with("alias_"))
}

fn sanitize_ident(s: &str) -> String {
    s.chars()
        .map(|c| if c.is_ascii_alphanumeric() { c } else { '_' })
        .collect()
}

fn extract_diagnostic_excerpt(output: &str) -> String {
    let lines: Vec<&str> = output
        .lines()
        .filter(|l| {
            let t = l.trim();
            !t.is_empty()
                && !t.starts_with("Compiling ")
                && !t.starts_with("Finished ")
                && !t.starts_with("Running ")
        })
        .collect();
    if lines.len() <= 20 {
        lines.join("\n")
    } else {
        // Prioritize lines around `error:` / `Undefined Behavior:` if present.
        if let Some(pos) = lines
            .iter()
            .position(|l| l.contains("Undefined Behavior:") || l.starts_with("error"))
        {
            let start = pos.saturating_sub(2);
            let end = (pos + 16).min(lines.len());
            lines[start..end].join("\n")
        } else {
            lines[..20].join("\n")
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn make_probe(case_id: &str, probe_kind: &str, target_rule_id: &str, pred: &str) -> MiriProbeSpec {
        MiriProbeSpec {
            case_id: case_id.to_string(),
            probe_kind: probe_kind.to_string(),
            obligation_id: Some("obl_0".to_string()),
            predicate_id: Some(pred.to_string()),
            target_rule_id: Some(target_rule_id.to_string()),
            expected_outcome: "ub".to_string(),
            harness_code: String::new(),
            check_tree_borrows: false,
            check_ctfe: false,
            extra_miriflags: Vec::new(),
            target_api_symbol: None,
            disable_debug_assertions: false,
        }
    }

    #[test]
    fn miri_output_classifier_distinguishes_ub_panic_compile_and_unsupported() {
        let ub = classify_miri_output(
            "stacked_borrows",
            Some(101),
            "error: Undefined Behavior: accessing memory with alignment 1, but alignment 4 is required",
            Some("C1.1_RawLoad"),
            None,
            None,
            12,
        );
        assert_eq!(ub.status, "ub_detected");
        assert_eq!(ub.ub_kind.as_deref(), Some("misaligned"));
        assert!(ub.matched_rule_family);

        let tb = classify_miri_output(
            "tree_borrows",
            Some(101),
            "error: Undefined Behavior: write access through <123> is forbidden by Tree Borrows",
            Some("C1.4_PtrToSharedRef"),
            None,
            None,
            15,
        );
        assert_eq!(tb.status, "ub_detected");
        assert_eq!(tb.ub_kind.as_deref(), Some("aliasing_tree_borrows"));
        assert!(tb.matched_rule_family);

        let panic_res = classify_miri_output(
            "stacked_borrows",
            Some(101),
            "thread 'test' panicked at src/lib.rs:10:5:\nassertion failed: x > 0",
            Some("C1.1_RawLoad"),
            None,
            None,
            8,
        );
        assert_eq!(panic_res.status, "panic");
        assert!(panic_res.ub_kind.is_none());

        let ffi_res = classify_miri_output(
            "stacked_borrows",
            Some(101),
            "error: unsupported operation: can't call foreign function `malloc`",
            Some("C4.2_AllocLifecycle"),
            None,
            None,
            9,
        );
        assert_eq!(ffi_res.status, "unsupported_miri_op");
    }

    #[test]
    fn zero_tests_executed_never_counts_as_pass() {
        let empty = classify_miri_output(
            "stacked_borrows",
            Some(0),
            "running 0 tests\n\ntest result: ok. 0 passed; 0 failed; 0 ignored;",
            Some("C1.1_RawLoad"),
            None,
            None,
            4,
        );
        assert_eq!(empty.status, "no_tests_executed");

        let base = make_probe("empty_base", "positive_baseline", "C1.1_RawLoad", "ptr_aligned");
        assert_eq!(
            synthesize_verdict(&base, empty.clone(), None, None, None).stage3_verdict,
            "Baseline_Failed_Compile_Or_Panic"
        );
        let audit = make_probe("empty_audit", "audit_witness", "C1.1_RawLoad", "ptr_aligned");
        assert_eq!(
            synthesize_verdict(&audit, empty, None, None, None).stage3_verdict,
            "Unresolved_Static_Concern"
        );
    }

    #[test]
    fn panic_is_never_refuted_and_debug_assert_retry_reveals_ub() {
        let panic_run = classify_miri_output(
            "stacked_borrows",
            Some(101),
            "thread 'test' panicked at src/lib.rs:3:5:\nassertion failed: idx < 2",
            Some("C1.1_RawLoad"),
            Some("target_pkg"),
            None,
            5,
        );
        let audit = make_probe("a", "audit_witness", "C1.1_RawLoad", "ptr_allocated_in_bounds");
        assert_eq!(
            synthesize_verdict(&audit, panic_run.clone(), Some(panic_run.clone()), None, None)
                .stage3_verdict,
            "Unverified_Panic_Or_Assert"
        );
        let neg = make_probe("n", "negative_witness", "C1.1_RawLoad", "ptr_allocated_in_bounds");
        assert_eq!(
            synthesize_verdict(&neg, panic_run.clone(), Some(panic_run.clone()), None, None)
                .stage3_verdict,
            "Unverified_Panic_Or_Assert"
        );
        let falsify = make_probe(
            "f",
            "discharge_falsification",
            "C1.1_RawLoad",
            "ptr_allocated_in_bounds",
        );
        assert_eq!(
            synthesize_verdict(&falsify, panic_run.clone(), Some(panic_run.clone()), None, None)
                .stage3_verdict,
            "Probe_Inconclusive"
        );

        let ub_retry = classify_miri_output(
            "stacked_borrows_no_debug_assert",
            Some(101),
            "error: Undefined Behavior: pointer arithmetic failed: out-of-bounds\nnote: inside `target_pkg::demo` at src/lib.rs:4:5",
            Some("C1.1_RawLoad"),
            Some("target_pkg"),
            None,
            6,
        );
        let audit_verdict = synthesize_verdict(&audit, panic_run.clone(), Some(ub_retry.clone()), None, None);
        assert_eq!(audit_verdict.stage3_verdict, "Confirmed_Defect");
        let neg_verdict = synthesize_verdict(&neg, panic_run, Some(ub_retry), None, None);
        assert_eq!(neg_verdict.stage3_verdict, "Verified_UB_Witness");
    }

    #[test]
    fn sb_only_aliasing_and_wrong_backtrace_do_not_auto_confirm_or_demote() {
        let sb_alias = classify_miri_output(
            "stacked_borrows",
            Some(101),
            "error: Undefined Behavior: trying to retag from <123> for SharedReadOnly permission\nnote: inside `target_pkg::demo` at src/lib.rs:10:5",
            Some("C1.1_RawLoad"),
            Some("target_pkg"),
            None,
            7,
        );
        let tb_pass = classify_miri_output(
            "tree_borrows",
            Some(0),
            "running 1 test\ntest t ... ok\ntest result: ok. 1 passed; 0 failed;",
            Some("C1.1_RawLoad"),
            Some("target_pkg"),
            None,
            7,
        );

        let audit = make_probe("a", "audit_witness", "C1.1_RawLoad", "alias_no_racing_write");
        assert_eq!(
            synthesize_verdict(&audit, sb_alias.clone(), None, Some(tb_pass.clone()), None)
                .stage3_verdict,
            "Unresolved_SB_Only_Aliasing"
        );
        let neg = make_probe("n", "negative_witness", "C1.1_RawLoad", "alias_no_racing_write");
        assert_eq!(
            synthesize_verdict(&neg, sb_alias.clone(), None, Some(tb_pass.clone()), None)
                .stage3_verdict,
            "Verified_UB_Witness_SB_Only"
        );
        let falsify = make_probe(
            "f",
            "discharge_falsification",
            "C1.1_RawLoad",
            "alias_no_racing_write",
        );
        let f_verdict = synthesize_verdict(&falsify, sb_alias, None, Some(tb_pass), None);
        assert_eq!(f_verdict.stage3_verdict, "Probe_SB_Only_Aliasing");
        assert!(!f_verdict.demote_discharge_to_residual);

        // Harness-only UB outside target crate backtrace (source snippet echo ignored!).
        let harness_ub = classify_miri_output(
            "stacked_borrows",
            Some(101),
            "error: Undefined Behavior: dereferencing pointer failed: 0x0\n  |\n4 |   target_pkg::foo(*std::ptr::null::<u8>());\n  |                   ^^^^^^^^^^^^^^^^^^^^^^^\nnote: inside `t` at tests/probe_001.rs:4:19",
            Some("C1.1_RawLoad"),
            Some("target_pkg"),
            None,
            5,
        );
        assert_eq!(harness_ub.target_crate_in_backtrace, Some(false));
        assert_eq!(
            synthesize_verdict(&audit, harness_ub.clone(), None, None, None).stage3_verdict,
            "Probe_UB_In_Harness_Or_Different_Family"
        );
        let f_harness = synthesize_verdict(&falsify, harness_ub, None, None, None);
        assert_eq!(f_harness.stage3_verdict, "Probe_UB_In_Harness_Or_Different_Family");
        assert!(!f_harness.demote_discharge_to_residual);
    }

    #[test]
    fn discharge_falsification_ub_triggers_auto_demotion() {
        let probe = make_probe("probe_align", "discharge_falsification", "C1.1_RawLoad", "ptr_aligned");
        let sb = classify_miri_output(
            "stacked_borrows",
            Some(101),
            "error: Undefined Behavior: accessing memory with alignment 1, but alignment 8 is required",
            Some("C1.1_RawLoad"),
            None,
            None,
            10,
        );
        let verdict = synthesize_verdict(&probe, sb, None, None, None);
        assert_eq!(verdict.stage3_verdict, "Discharge_Falsified_Demote_To_Residual");
        assert!(verdict.demote_discharge_to_residual);
    }

    #[test]
    fn audit_witness_maps_to_confirmed_refuted_or_unresolved() {
        let probe = make_probe("audit_missing_align", "audit_witness", "C1.1_RawLoad", "ptr_aligned");
        let ub = classify_miri_output(
            "stacked_borrows",
            Some(101),
            "error: Undefined Behavior: accessing memory with alignment 1, but alignment 4 is required",
            Some("C1.1_RawLoad"),
            None,
            None,
            10,
        );
        assert_eq!(
            synthesize_verdict(&probe, ub, None, None, None).stage3_verdict,
            "Confirmed_Defect"
        );

        let pass = classify_miri_output(
            "stacked_borrows",
            Some(0),
            "running 1 test\ntest t ... ok\ntest result: ok. 1 passed; 0 failed;",
            Some("C1.1_RawLoad"),
            None,
            None,
            5,
        );
        assert_eq!(
            synthesize_verdict(&probe, pass, None, None, None).stage3_verdict,
            "Refuted_False_Positive"
        );

        let unsupported = classify_miri_output(
            "stacked_borrows",
            Some(101),
            "error: unsupported operation: inline assembly is not supported",
            Some("C1.1_RawLoad"),
            None,
            None,
            5,
        );
        assert_eq!(
            synthesize_verdict(&probe, unsupported, None, None, None).stage3_verdict,
            "Unresolved_Static_Concern"
        );
    }
}

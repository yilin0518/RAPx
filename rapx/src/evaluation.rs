//! Collect the Rustdoc contracts and source comments for a compiled crate.

mod collect;
mod docs;
mod report;
mod source;

use crate::cli::EvaluationArgs;
use anyhow::{Context, Result, ensure};
use rustc_middle::ty::TyCtxt;
use serde::{Deserialize, Serialize};
use std::{
    collections::BTreeMap,
    env, fs,
    io::{BufReader, BufWriter, Write},
    path::Path,
};
use tempfile::NamedTempFile;

/// Private directory where concurrent rustc invocations write their report data.
pub const REPORT_PARTS_DIR_ENV: &str = "RAPX_EVALUATION_PARTS";

#[derive(Serialize, Deserialize)]
struct CrateReport {
    package: String,
    crate_name: String,
    target: String,
    crate_types: Vec<String>,
    features: Vec<String>,
    documentation: Documentation,
    scopes: BTreeMap<String, ScopeDoc>,
    apis: Vec<Api>,
    callees: Vec<ApiDoc>,
}

#[derive(Serialize, Deserialize)]
struct Api {
    item: ApiDoc,
    parents: Vec<NavigationItem>,
    documentation: Documentation,
    trait_documentation: Option<Documentation>,
    is_unsafe: bool,
    public_api: bool,
    calls: Vec<Call>,
}

#[derive(Serialize, Deserialize)]
struct ApiDoc {
    #[serde(flatten)]
    navigation: NavigationItem,
    path: String,
    signature: String,
    foreign_declaration: bool,
    location: Option<Location>,
    inherited_from: Option<ItemReference>,
    safety: Text,
    contract: Vec<String>,
}

#[derive(Serialize, Deserialize)]
struct NavigationItem {
    key: String,
    name: String,
    kind: String,
}

#[derive(Serialize, Deserialize)]
struct ItemReference {
    key: String,
    path: String,
}

#[derive(Serialize, Deserialize)]
struct ScopeDoc {
    signature: String,
    location: Option<Location>,
    documentation: Documentation,
}

#[derive(Serialize, Deserialize)]
struct Documentation {
    html: String,
    summary: String,
}

#[derive(Clone, Serialize, Deserialize)]
struct Location {
    file: String,
    line: usize,
    column: usize,
}

#[derive(Serialize, Deserialize)]
struct Call {
    callee: Option<usize>,
    location: Option<Location>,
    source: Option<String>,
    excerpt: Option<SourceExcerpt>,
    reason: Text,
    reason_location: Option<Location>,
    block_comment: bool,
}

#[derive(Serialize, Deserialize)]
struct SourceExcerpt {
    first_line: usize,
    last_call_line: usize,
    lines: Vec<String>,
}

#[derive(Serialize, Deserialize)]
#[serde(tag = "status", content = "text", rename_all = "snake_case")]
enum Text {
    Present(String),
    Empty(String),
    Missing,
    Unavailable,
}

pub(crate) fn evaluate(tcx: TyCtxt<'_>, options: &EvaluationArgs) -> Result<()> {
    let data = collect::collect(tcx);
    if let Some(directory) = env::var_os(REPORT_PARTS_DIR_ENV) {
        let part = tempfile::Builder::new()
            .suffix(".json")
            .tempfile_in(directory)?;
        let mut writer = BufWriter::new(part.as_file());
        serde_json::to_writer(&mut writer, &data)?;
        writer.flush()?;
        drop(writer);
        part.keep()?;
        Ok(())
    } else {
        write_report(&[data], &options.output)
    }
}

/// Write one report after Cargo finishes collecting the selected crate targets.
pub fn write_from_parts(parts: &Path, output: &Path) -> Result<()> {
    let mut reports = Vec::new();
    for entry in fs::read_dir(parts)? {
        let path = entry?.path();
        let reader = BufReader::new(fs::File::open(&path)?);
        reports.push(
            serde_json::from_reader(reader)
                .with_context(|| format!("could not read {}", path.display()))?,
        );
    }
    ensure!(!reports.is_empty(), "Cargo did not evaluate a crate target");
    reports.sort_by(|left: &CrateReport, right| {
        (
            &left.package,
            &left.crate_name,
            &left.target,
            &left.crate_types,
        )
            .cmp(&(
                &right.package,
                &right.crate_name,
                &right.target,
                &right.crate_types,
            ))
    });
    write_report(&reports, output)
}

fn write_report(reports: &[CrateReport], output: &Path) -> Result<()> {
    let parent = output
        .parent()
        .filter(|directory| !directory.as_os_str().is_empty())
        .unwrap_or_else(|| Path::new("."));
    fs::create_dir_all(parent)?;
    let mut file = NamedTempFile::new_in(parent)?;
    let mut writer = BufWriter::new(file.as_file_mut());
    report::write(&mut writer, reports)?;
    writer.flush()?;
    drop(writer);
    file.persist(output)?;
    Ok(())
}

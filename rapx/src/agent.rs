pub mod collector;
pub mod hazards;
pub mod miri_oracle;
pub mod model;
pub mod spec;
pub mod stage2;
pub mod ub_rules;

use crate::agent::spec::AgentSafetySpec;
use crate::cli::{AgentAction, AgentArgs};
use rustc_middle::ty::TyCtxt;
use serde::Serialize;
use std::{fs, path::Path};

/// Entry point for the `cargo rapx agent` subcommand.
pub struct AgentQueryRunner<'tcx> {
    tcx: TyCtxt<'tcx>,
    args: AgentArgs,
}

impl<'tcx> AgentQueryRunner<'tcx> {
    pub fn new(tcx: TyCtxt<'tcx>, args: AgentArgs) -> Self {
        Self { tcx, args }
    }

    pub fn run(&mut self) {
        match &self.args.action {
            AgentAction::Inventory {
                pub_only,
                missing_only,
                include_safe_unsafe,
                module,
                output,
            } => {
                let report = collector::build_inventory(
                    self.tcx,
                    *pub_only,
                    *missing_only,
                    *include_safe_unsafe,
                    module.as_deref(),
                );
                emit_json(&report, output.as_deref());
            }
            AgentAction::Query {
                api,
                depth,
                redact_doc,
                spec,
                output,
            } => {
                let loaded_spec = match AgentSafetySpec::load(spec.as_deref()) {
                    Ok(s) => s,
                    Err(err) => {
                        rap_error!("{err}");
                        return;
                    }
                };
                let report =
                    collector::build_query_report(self.tcx, api, *depth, *redact_doc, &loaded_spec);
                emit_json(&report, output.as_deref());
            }
            AgentAction::Batch {
                pub_only,
                missing_only,
                include_safe_unsafe,
                module,
                depth,
                redact_doc,
                spec,
                output_dir,
            } => {
                let loaded_spec = match AgentSafetySpec::load(spec.as_deref()) {
                    Ok(s) => s,
                    Err(err) => {
                        rap_error!("{err}");
                        return;
                    }
                };
                match collector::write_batch_export(
                    self.tcx,
                    *pub_only,
                    *missing_only,
                    *include_safe_unsafe,
                    module.as_deref(),
                    *depth,
                    *redact_doc,
                    &loaded_spec,
                    output_dir,
                ) {
                    Ok(index) => {
                        rap_info!(
                            "Exported {} API contexts for crate `{}` into `{}`.",
                            index.total_exported,
                            index.crate_name,
                            output_dir.display()
                        );
                    }
                    Err(err) => {
                        rap_error!("Failed to write batch export to `{}`: {err}", output_dir.display());
                    }
                }
            }
            AgentAction::VerifyMiri(miri_args) => {
                miri_oracle::run_cli(miri_args);
            }
        }
    }
}

fn emit_json<T: Serialize>(value: &T, output: Option<&Path>) {
    let json = serde_json::to_string_pretty(value).expect("failed to serialize agent JSON");
    match output {
        Some(path) => {
            if let Some(parent) = path.parent()
                && !parent.as_os_str().is_empty()
                && let Err(err) = fs::create_dir_all(parent)
            {
                rap_error!("Failed to create parent directory `{}`: {err}", parent.display());
                return;
            }
            if let Err(err) = fs::write(path, &json) {
                rap_error!("Failed to write JSON to `{}`: {err}", path.display());
            } else {
                rap_info!("Wrote agent query JSON to `{}`.", path.display());
            }
        }
        None => {
            println!("{json}");
        }
    }
}

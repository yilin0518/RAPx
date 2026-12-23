use clap::Args;
use std::path::PathBuf;

#[derive(Args, Clone, Debug)]
pub struct EvaluationArgs {
    /// Path of the HTML report.
    #[arg(long, default_value = "rapx-evaluation.html")]
    pub output: PathBuf,
}

use clap::{Args, Subcommand};
use std::path::PathBuf;

/// Arguments for the `agent` command: on-demand static analysis queries designed for AI Agents.
#[derive(Debug, Clone, Args)]
#[command(arg_required_else_help = true)]
pub struct AgentArgs {
    #[command(subcommand)]
    pub action: AgentAction,
}

#[derive(Debug, Clone, Subcommand)]
pub enum AgentAction {
    /// List unsafe APIs (and optionally functions with unsafe blocks), doc status, and sibling groups as JSON
    Inventory {
        /// Only include public/exported items
        #[arg(long)]
        pub_only: bool,
        /// Only include items missing a `# Safety` section
        #[arg(long)]
        missing_only: bool,
        /// Also include safe functions that contain unsafe blocks/operations
        #[arg(long)]
        include_safe_unsafe: bool,
        /// Filter items whose module path contains this substring
        #[arg(long)]
        module: Option<String>,
        /// Write JSON output to a file path instead of stdout
        #[arg(short, long)]
        output: Option<PathBuf>,
    },
    /// Query deep MIR/HIR static safety context for matching API(s) as structured JSON
    Query {
        /// Exact or substring match against item def_path (e.g. `MyVec::set_len`)
        #[arg(long)]
        api: String,
        /// Max interprocedural depth for resolving unsafe callees
        #[arg(long, default_value_t = 3)]
        depth: usize,
        /// Redact existing `# Safety` documentation and local `std-api-requires.json` lookups (for leak-free benchmarks)
        #[arg(long)]
        redact_doc: bool,
        /// Optional custom JSON spec file overriding/extending built-in tag-to-slot and fallback rules
        #[arg(long)]
        spec: Option<PathBuf>,
        /// Write JSON output to a file path instead of stdout
        #[arg(short, long)]
        output: Option<PathBuf>,
    },
    /// Export structured static safety context for all matching unsafe APIs in a single pass
    Batch {
        /// Only include public/exported items
        #[arg(long)]
        pub_only: bool,
        /// Only include items missing a `# Safety` section
        #[arg(long)]
        missing_only: bool,
        /// Also include safe functions that contain unsafe blocks/operations
        #[arg(long)]
        include_safe_unsafe: bool,
        /// Filter items whose module path contains this substring
        #[arg(long)]
        module: Option<String>,
        /// Max interprocedural depth for resolving unsafe callees
        #[arg(long, default_value_t = 3)]
        depth: usize,
        /// Redact existing `# Safety` documentation and local `std-api-requires.json` lookups (for leak-free benchmarks)
        #[arg(long)]
        redact_doc: bool,
        /// Optional custom JSON spec file overriding/extending built-in tag-to-slot and fallback rules
        #[arg(long)]
        spec: Option<PathBuf>,
        /// Output directory (writes `index.json` plus one JSON file per API)
        #[arg(short, long)]
        output_dir: PathBuf,
    },
    /// Run Stage III deterministic bidirectional Miri Oracle verification on witness/probe JSON
    VerifyMiri(VerifyMiriArgs),
}

#[derive(Debug, Clone, Args)]
pub struct VerifyMiriArgs {
    /// Path to a JSON request file (`MiriBatchRequest` or single `MiriProbeSpec`)
    #[arg(long)]
    pub request: PathBuf,
    /// Optional path to write structured JSON verdict report (default: stdout)
    #[arg(short, long)]
    pub output: Option<PathBuf>,
    /// Per-probe execution timeout in seconds
    #[arg(long, default_value_t = 60)]
    pub timeout_secs: u64,
}

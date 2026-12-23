use rustc_hir::{
    BinOpKind, BlockCheckMode, Expr, ExprKind, Node, UnsafeSource, def_id::LOCAL_CRATE,
};
use rustc_lexer::{FrontmatterAllowed, TokenKind, tokenize};
use rustc_middle::ty::TyCtxt;
use rustc_span::{
    BytePos, FileName, RealFileName, RemapPathScopeComponents, SourceFile, Span,
    hygiene::DesugaringKind,
};
use std::{
    collections::HashMap,
    env,
    path::{self, Path, PathBuf},
    sync::Arc,
};

use super::{Call, Location, SourceExcerpt, Text, docs::is_placeholder};

const CONTEXT_LINES: usize = 3;
const MAX_EXCERPT_LINES: usize = 24;

pub(super) struct Sources<'tcx> {
    pub(super) tcx: TyCtxt<'tcx>,
    crate_dir: Option<PathBuf>,
    files: HashMap<BytePos, FileSource>,
}

impl<'tcx> Sources<'tcx> {
    pub(super) fn new(tcx: TyCtxt<'tcx>) -> Self {
        let manifest_dir =
            env::var_os("CARGO_MANIFEST_DIR").and_then(|dir| path::absolute(dir).ok());
        let crate_file = tcx
            .sess
            .local_crate_source_file()
            .and_then(RealFileName::into_local_path)
            .and_then(|file| path::absolute(file).ok());
        let crate_dir = crate_file
            .as_deref()
            .and_then(|file| crate_directory(file, manifest_dir.as_deref()))
            .map(Path::to_path_buf)
            .or(manifest_dir);
        Self {
            tcx,
            crate_dir,
            files: HashMap::new(),
        }
    }

    pub(super) fn location(&self, span: Span) -> Option<Location> {
        if span.is_dummy() {
            return None;
        }
        let position = self.tcx.sess.source_map().lookup_char_pos(span.lo());
        (position.line != 0).then(|| Location {
            file: self.filename(&position.file),
            line: position.line,
            column: position.col.0 + 1,
        })
    }

    fn filename(&self, file: &SourceFile) -> String {
        let real_name = match &file.name {
            FileName::Real(name) | FileName::DocTest(name, _) => name,
            FileName::Custom(name) => return short_path(Path::new(name)),
            _ => {
                return self
                    .tcx
                    .sess
                    .source_map()
                    .filename_for_diagnostics(&file.name)
                    .to_string();
            }
        };
        let diagnostics_path = real_name.path(RemapPathScopeComponents::DIAGNOSTICS);
        if file.cnum == LOCAL_CRATE {
            if let Some(root) = &self.crate_dir
                && let Some(local) = real_name.local_path()
                && let Ok(local) = path::absolute(local)
                && let Some(relative) = relative_path(root, &local)
            {
                return portable_path(&relative);
            }
            return short_path(diagnostics_path);
        }

        let relative = package_directory(diagnostics_path)
            .and_then(|root| diagnostics_path.strip_prefix(root).ok())
            .map_or_else(|| short_path(diagnostics_path), portable_path);
        format!("{}/{relative}", self.tcx.crate_name(file.cnum))
    }

    pub(super) fn call(&mut self, expr: &Expr<'tcx>, callee: Option<usize>) -> Call {
        let tcx = self.tcx;
        let map = tcx.sess.source_map();
        let span = expr.span.source_callsite();
        let mut call = Call {
            callee,
            location: self.location(span),
            source: None,
            excerpt: None,
            reason: Text::Unavailable,
            reason_location: None,
            block_comment: false,
        };
        let Some(location_info) = &call.location else {
            return call;
        };
        let file = map.lookup_source_file(span.lo());
        call.excerpt = excerpt(&file, span, location_info.line);
        if call.excerpt.is_none() {
            call.source = map.span_to_snippet(span).ok().map(short_snippet);
        }
        if expr.span.from_expansion() {
            return call;
        }
        let Some(text) = &file.src else {
            return call;
        };
        let source = self
            .files
            .entry(file.start_pos)
            .or_insert_with(|| FileSource::new(Arc::clone(text)));
        call.reason = Text::Missing;
        for (anchor, block_comment) in anchors(tcx, expr) {
            let anchor = match anchor.desugaring_kind() {
                Some(DesugaringKind::ForLoop | DesugaringKind::WhileLoop) => {
                    anchor.parent_callsite().unwrap_or(anchor)
                }
                _ => anchor,
            };
            if anchor.is_dummy() || anchor.from_expansion() || !file.contains(anchor.lo()) {
                continue;
            }
            let offset = (anchor.lo() - file.start_pos).0 as usize;
            if let Some((start, reason)) = source.comment_before(offset) {
                call.reason = reason;
                let position = file.start_pos + BytePos(start as u32);
                call.reason_location = self.location(span.with_lo(position));
                call.block_comment = block_comment;
                break;
            }
        }
        call
    }
}

fn crate_directory<'a>(crate_file: &'a Path, manifest_dir: Option<&'a Path>) -> Option<&'a Path> {
    // Targets can point outside the Cargo package containing the build manifest.
    manifest_dir
        .filter(|dir| crate_file.starts_with(dir))
        .or_else(|| package_directory(crate_file))
        .or_else(|| crate_file.parent())
}

fn package_directory(path: &Path) -> Option<&Path> {
    path.parent()?
        .ancestors()
        .find(|dir| dir.join("Cargo.toml").is_file())
}

fn relative_path(root: &Path, path: &Path) -> Option<PathBuf> {
    for (levels, ancestor) in root.ancestors().enumerate() {
        if ancestor.has_root()
            && let Ok(suffix) = path.strip_prefix(ancestor)
        {
            let mut relative = PathBuf::from_iter(std::iter::repeat_n("..", levels));
            relative.push(suffix);
            return Some(relative);
        }
    }
    None
}

fn portable_path(path: &Path) -> String {
    path.to_string_lossy().replace('\\', "/")
}

fn short_path(path: &Path) -> String {
    let path = portable_path(path);
    let drive_prefixed = path.as_bytes().get(1) == Some(&b':');
    let path_without_drive = if drive_prefixed { &path[2..] } else { &path };
    if path_without_drive.starts_with('/') || drive_prefixed || path.contains("://") {
        if let Some((_, suffix)) = path.rsplit_once("/src/") {
            return format!("src/{suffix}");
        }
        return path_without_drive
            .rsplit('/')
            .next()
            .unwrap_or_default()
            .to_owned();
    }
    path
}

fn excerpt(file: &SourceFile, span: Span, call_line: usize) -> Option<SourceExcerpt> {
    let first_line = call_line.saturating_sub(CONTEXT_LINES).max(1);
    let end = if span.hi() > span.lo() {
        span.hi() - BytePos(1)
    } else {
        span.lo()
    };
    let last_call_line = if file.contains(end) {
        file.lookup_line(file.relative_position(end))
            .map_or(call_line, |line| line + 1)
    } else {
        call_line
    };
    let last_line = (last_call_line + CONTEXT_LINES).min(first_line + MAX_EXCERPT_LINES - 1);
    let lines: Vec<_> = (first_line..=last_line)
        .map_while(|line| file.get_line(line - 1))
        .map(|line| short_snippet(line.into_owned()))
        .collect();
    (!lines.is_empty()).then_some(SourceExcerpt {
        first_line,
        last_call_line,
        lines,
    })
}

fn short_snippet(mut source: String) -> String {
    if let Some((end, _)) = source.char_indices().nth(1200) {
        source.truncate(end);
        source.push('…');
    }
    source
}

fn anchors(tcx: TyCtxt<'_>, expr: &Expr<'_>) -> Vec<(Span, bool)> {
    let mut anchors = vec![(expr.span, false)];
    let mut statement = None;
    let mut parents = tcx.hir_parent_iter(expr.hir_id).peekable();
    while let Some((_, node)) = parents.next() {
        match node {
            Node::Stmt(stmt) => {
                statement.get_or_insert(stmt.span);
            }
            Node::Expr(parent) => {
                if let ExprKind::Block(block, _) = parent.kind
                    && block.rules == BlockCheckMode::UnsafeBlock(UnsafeSource::UserProvided)
                {
                    if let Some(span) = statement {
                        anchors.push((span, false));
                    }
                    anchors.push((parent.span, true));
                    // A marker can sit before the leading operator of a short-circuited block.
                    if let Some((_, Node::Expr(binary))) = parents.peek()
                        && let ExprKind::Binary(op, _, right) = binary.kind
                        && right.hir_id == parent.hir_id
                        && matches!(op.node, BinOpKind::And | BinOpKind::Or)
                    {
                        anchors.push((op.span, true));
                    }

                    // A marker immediately inside the block can be shared by its calls.
                    if let Some(first) = block
                        .stmts
                        .first()
                        .map(|stmt| stmt.span)
                        .or_else(|| block.expr.map(|tail| tail.span))
                    {
                        anchors.push((first, true));
                    }
                    // A marker may describe a containing expression, such as a
                    // closure argument or an if-let test. Keep the lookup within
                    // the surrounding source block or match arm.
                    for (_, outer) in parents {
                        let boundary = match outer {
                            Node::Expr(expr) => {
                                anchors.push((expr.span, true));
                                continue;
                            }
                            Node::Stmt(stmt) => stmt.span,
                            Node::Arm(arm) => arm.span,
                            Node::Block(_)
                            | Node::Item(_)
                            | Node::ImplItem(_)
                            | Node::TraitItem(_) => {
                                break;
                            }
                            _ => continue,
                        };
                        anchors.push((boundary, true));
                        break;
                    }
                    return anchors;
                }
            }
            Node::Item(_) | Node::ImplItem(_) | Node::TraitItem(_) => break,
            _ => {}
        }
    }
    if let Some(span) = statement {
        anchors.push((span, false));
    }
    anchors
}

struct FileSource {
    text: Arc<String>,
    tokens: Vec<SourceToken>,
}

struct SourceToken {
    start: usize,
    end: usize,
    kind: TokenKind,
}

impl FileSource {
    fn new(text: Arc<String>) -> Self {
        let mut offset = 0;
        let tokens = tokenize(&text, FrontmatterAllowed::Yes)
            .map(|token| {
                let start = offset;
                offset += token.len as usize;
                SourceToken {
                    start,
                    end: offset,
                    kind: token.kind,
                }
            })
            .collect();
        Self { text, tokens }
    }

    fn comment_before(&self, offset: usize) -> Option<(usize, Text)> {
        // cfg_select! keeps the selected expression but removes its arm from the HIR.
        // A standalone wildcard arrow on the line still locates that arm in the source.
        let prefix = self.text.get(..offset)?.rsplit('\n').next()?.trim_start();
        let offset = match prefix.strip_prefix('_') {
            Some(arrow) if arrow.trim() == "=>" => offset - prefix.len(),
            _ => offset,
        };
        let end = self.tokens.partition_point(|token| token.end <= offset);
        if end > 0
            && !self
                .text
                .get(self.tokens[end - 1].end..offset)?
                .trim()
                .is_empty()
        {
            return None;
        }
        let mut last_comment = None;
        let mut continuation = false;
        for token in self.tokens[..end].iter().rev() {
            let text = &self.text[token.start..token.end];
            match token.kind {
                TokenKind::Whitespace
                    if text.bytes().filter(|byte| *byte == b'\n').take(2).count() < 2 =>
                {
                    continue;
                }
                TokenKind::LineComment { doc_style: None } => {
                    let line = self.text[..token.start]
                        .rsplit('\n')
                        .next()
                        .unwrap_or_default();
                    if !line.trim().is_empty() {
                        break;
                    }
                }
                TokenKind::BlockComment {
                    doc_style: None,
                    terminated: true,
                } => {}
                _ => break,
            }
            let last = *last_comment.get_or_insert(token.end);
            let content = text
                .strip_prefix("//")
                .or_else(|| {
                    text.strip_prefix("/*")
                        .and_then(|body| body.strip_suffix("*/"))
                })
                .unwrap_or_default();
            if let Some(nonempty) = safety_marker(content) {
                let comment = self.text[token.start..last].to_owned();
                let reason = if nonempty || continuation {
                    Text::Present(comment)
                } else {
                    Text::Empty(comment)
                };
                return Some((token.start, reason));
            }
            continuation |= content
                .lines()
                .any(|line| !is_placeholder(comment_line(line)));
        }
        None
    }
}

fn comment_line(line: &str) -> &str {
    line.trim().trim_start_matches('*').trim()
}

fn safety_marker(comment: &str) -> Option<bool> {
    let mut lines = comment.lines().map(comment_line);
    while let Some(line) = lines.next() {
        let (marker, body) = line.split_once(':').unwrap_or((line, ""));
        if marker.trim().eq_ignore_ascii_case("SAFETY") {
            return Some(!is_placeholder(body) || lines.any(|line| !is_placeholder(line)));
        }
    }
    None
}

#[cfg(test)]
mod tests {
    use super::*;
    use rustc_span::{
        FileName,
        source_map::{FilePathMapping, SourceMap},
    };

    #[test]
    fn locations_use_the_package_containing_the_crate_source() {
        let directory = tempfile::tempdir().unwrap();
        let package = directory.path().join("package");
        let fixture_manifest = directory.path().join("fixture");
        std::fs::create_dir(&package).unwrap();
        std::fs::write(package.join("Cargo.toml"), "").unwrap();

        let crate_file = package.join("src/lib.rs");
        assert_eq!(
            crate_directory(&crate_file, Some(&fixture_manifest)),
            Some(package.as_path())
        );
        assert_eq!(
            crate_directory(&crate_file, Some(directory.path())),
            Some(directory.path())
        );
        assert_eq!(
            portable_path(&relative_path(&package, &crate_file).unwrap()),
            "src/lib.rs"
        );
        let shared_file = directory.path().join("shared/helpers.rs");
        assert_eq!(
            portable_path(&relative_path(&package, &shared_file).unwrap()),
            "../shared/helpers.rs"
        );
    }

    #[test]
    fn fallback_paths_remove_machine_prefixes() {
        for path in [
            r"D:\toolchain\library\core\src\mem\maybe_uninit.rs",
            "/rustc/hash/library/core/src/mem/maybe_uninit.rs",
            "src/mem/maybe_uninit.rs",
        ] {
            assert_eq!(short_path(Path::new(path)), "src/mem/maybe_uninit.rs");
        }
        assert_eq!(
            short_path(Path::new(r"\\server\share\generated.rs")),
            "generated.rs"
        );
    }

    #[test]
    fn excerpt_uses_source_lines_and_the_exclusive_end_of_a_call_span() {
        let text = concat!(
            "// SAFETY: the inputs are ready.\n",
            "unsafe {\n",
            "    foreign_call(\n",
            "        \"参数\",\n",
            "    )\n",
            "}\n",
            "\n",
            "next();\n",
        );
        let map = SourceMap::new(FilePathMapping::empty());
        let file = map.new_source_file(FileName::Custom("fixture.rs".to_owned()), text.to_owned());
        let start = file.start_pos + BytePos(text.find("foreign_call").unwrap() as u32);
        let end = file.start_pos + BytePos(text.find('}').unwrap() as u32);
        let shown = excerpt(&file, Span::with_root_ctxt(start, end), 3).unwrap();
        assert_eq!(shown.first_line, 1);
        assert_eq!(shown.last_call_line, 5);
        assert_eq!(shown.lines, text.lines().collect::<Vec<_>>());
    }

    #[test]
    fn links_multiline_reasons_and_ignores_markers_in_code() {
        let text = concat!(
            "let s = \"// SAFETY: literal\";\n",
            "first(); // SAFETY: first call only\n",
            "second();\n",
            "// SaFeTy:\n",
            "// Checked above.\n",
            "third();\n",
            "// SAFETY:\n",
            "fourth();\n",
        );
        let file = FileSource::new(Arc::new(text.to_owned()));
        assert!(
            file.comment_before(text.find("first();").unwrap())
                .is_none()
        );
        assert!(
            file.comment_before(text.find("second();").unwrap())
                .is_none()
        );
        assert!(matches!(
            file.comment_before(text.find("third();").unwrap()),
            Some((_, Text::Present(_)))
        ));
        assert!(matches!(
            file.comment_before(text.find("fourth();").unwrap()),
            Some((_, Text::Empty(_)))
        ));
    }

    #[test]
    fn finds_a_comment_above_a_wildcard_arm_with_only_its_expression_in_hir() {
        let text = concat!(
            "// SAFETY: the inputs are ready.\n",
            "    _  => unsafe { first() },\n",
            "    _  => unsafe { second() },\n",
        );
        let file = FileSource::new(Arc::new(text.to_owned()));
        assert!(matches!(
            file.comment_before(text.find("unsafe { first").unwrap()),
            Some((0, Text::Present(_)))
        ));
        assert!(
            file.comment_before(text.find("unsafe { second").unwrap())
                .is_none()
        );
    }
}

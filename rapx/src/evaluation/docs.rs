use crate::compat::get_all_attrs;
use pulldown_cmark::{Event, HeadingLevel, Options, Parser, Tag, TagEnd, html};
use rustc_ast::attr::AttributeExt;
use rustc_hir::def_id::DefId;
use rustc_middle::ty::TyCtxt;

use super::{Documentation, Text};

pub(super) fn read(tcx: TyCtxt<'_>, def_id: DefId) -> Option<String> {
    let docs: Vec<_> = get_all_attrs(tcx, def_id)
        .iter()
        .filter_map(|attr| attr.doc_str())
        .map(|symbol| symbol.to_string())
        .collect();
    (!docs.is_empty()).then(|| docs.join("\n"))
}

pub(super) fn safety_section(markdown: Option<&str>, local: bool) -> Text {
    match markdown {
        Some(text) => find_section(text),
        None if local => Text::Missing,
        None => Text::Unavailable,
    }
}

pub(super) fn render(markdown: &str) -> Documentation {
    let options =
        Options::ENABLE_TABLES | Options::ENABLE_STRIKETHROUGH | Options::ENABLE_FOOTNOTES;
    let mut html_output = String::new();
    let mut keep_link = false;
    let events = Parser::new_ext(markdown, options).filter_map(|event| match event {
        // Repository documents are untrusted. Keep their markup as readable text.
        Event::Html(text) | Event::InlineHtml(text) => Some(Event::Text(text)),
        Event::Start(Tag::Image { .. }) | Event::End(TagEnd::Image) => None,
        Event::Start(Tag::Link { ref dest_url, .. }) => {
            keep_link = is_safe_link(dest_url);
            keep_link.then_some(event)
        }
        Event::End(TagEnd::Link) => std::mem::take(&mut keep_link).then_some(event),
        Event::Start(Tag::Heading {
            level,
            id,
            classes,
            attrs,
        }) => Some(Event::Start(Tag::Heading {
            level: child_heading(level),
            id,
            classes,
            attrs,
        })),
        Event::End(TagEnd::Heading(level)) => {
            Some(Event::End(TagEnd::Heading(child_heading(level))))
        }
        _ => Some(event),
    });
    html::push_html(&mut html_output, events);
    Documentation {
        html: html_output,
        summary: summary(markdown),
    }
}

fn is_safe_link(url: &str) -> bool {
    let url = url.to_ascii_lowercase();
    url.starts_with("https://") || url.starts_with("http://") || url.starts_with('#')
}

fn child_heading(level: HeadingLevel) -> HeadingLevel {
    match level {
        HeadingLevel::H1 => HeadingLevel::H2,
        HeadingLevel::H2 => HeadingLevel::H3,
        HeadingLevel::H3 => HeadingLevel::H4,
        HeadingLevel::H4 => HeadingLevel::H5,
        HeadingLevel::H5 | HeadingLevel::H6 => HeadingLevel::H6,
    }
}

fn summary(markdown: &str) -> String {
    let mut events = Parser::new(markdown);
    if !matches!(events.next(), Some(Event::Start(Tag::Paragraph))) {
        return String::new();
    }
    let mut text = String::new();
    for event in events.take_while(|event| !matches!(event, Event::End(TagEnd::Paragraph))) {
        match event {
            Event::Text(value) | Event::Code(value) => text.push_str(&value),
            Event::SoftBreak | Event::HardBreak => text.push(' '),
            _ => {}
        }
    }
    match text.char_indices().nth(160) {
        Some((end, _)) => format!("{}…", text[..end].trim_end()),
        None => text,
    }
}

fn find_section(markdown: &str) -> Text {
    let mut heading = None;
    let mut title = String::new();
    let mut section: Option<(HeadingLevel, usize)> = None;
    for (event, range) in Parser::new(markdown).into_offset_iter() {
        match event {
            Event::Start(Tag::Heading { level, .. }) => {
                if let Some((safety_level, start)) = section
                    && level <= safety_level
                {
                    return section_text(markdown.get(start..range.start).unwrap_or_default());
                }
                heading = Some(level);
                title.clear();
            }
            Event::Text(text) | Event::Code(text) if heading.is_some() => title.push_str(&text),
            Event::End(TagEnd::Heading(_)) => {
                if let Some(level) = heading.take()
                    && section.is_none()
                    && title
                        .trim()
                        .trim_end_matches(':')
                        .eq_ignore_ascii_case("safety")
                {
                    section = Some((level, range.end));
                }
            }
            _ => {}
        }
    }
    match section {
        Some((_, start)) => section_text(&markdown[start..]),
        None => Text::Missing,
    }
}

fn section_text(text: &str) -> Text {
    let text = text.trim();
    if is_placeholder(text) {
        Text::Empty(text.to_owned())
    } else {
        Text::Present(text.to_owned())
    }
}

pub(super) fn is_placeholder(text: &str) -> bool {
    let text = text.trim();
    text.is_empty()
        || text.eq_ignore_ascii_case("TODO")
        || text.eq_ignore_ascii_case("TODO:")
        || text == "..."
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn takes_the_safety_section_through_subheadings() {
        let markdown = "# Safety:\n\nBe within bounds.\n\n## Details\nCheck the input.\n\n# Examples\nExample.";
        let Text::Present(text) = find_section(markdown) else {
            panic!("expected a safety section");
        };
        assert_eq!(text, "Be within bounds.\n\n## Details\nCheck the input.");
    }

    #[test]
    fn distinguishes_empty_sections_and_example_headings() {
        assert!(matches!(
            find_section("# Safety\n\nTODO\n\n# Example"),
            Text::Empty(_)
        ));
        assert!(matches!(
            find_section("```text\n# Safety\n```"),
            Text::Missing
        ));
    }

    #[test]
    fn renders_doc_sections_without_executing_repository_markup() {
        let markdown = "A **short** summary with `Rust`.\n\n# Safety\n\n\
                        1. For details, see [text](#examples).\n\n\
                        [Unsafe URL](javascript:alert%281%29) and [docs](https://doc.rust-lang.org/).\n\n\
                        <img src=x onerror=alert(1)>\n\n![description](https://example.com/image.png)";
        let rendered = render(markdown);
        assert_eq!(rendered.summary, "A short summary with Rust.");
        assert!(rendered.html.contains("<h2>Safety</h2>"));
        assert!(rendered.html.contains("<ol>"));
        assert!(rendered.html.contains("href=\"#examples\""));
        assert!(
            rendered
                .html
                .contains("href=\"https://doc.rust-lang.org/\"")
        );
        assert!(rendered.html.contains("Unsafe URL"));
        assert!(rendered.html.contains("&lt;img"));
        assert!(rendered.html.contains("description"));
        assert!(!rendered.html.contains("javascript:"));
        assert!(!rendered.html.contains("<img"));
    }
}

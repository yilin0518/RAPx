use std::io::Write;

use super::CrateReport;

pub(super) fn write(out: &mut impl Write, reports: &[CrateReport]) -> anyhow::Result<()> {
    let data = serde_json::to_string(reports)?;
    write!(
        out,
        "<!doctype html>\n\
         <html lang=\"en\"><head><meta charset=\"utf-8\">\
         <meta name=\"viewport\" content=\"width=device-width, initial-scale=1\">\
         <title>RAPx Safety Documentation</title><style>{}</style></head>\n\
         <body><div id=\"report\" class=\"report-layout\"></div>\n\
         <noscript>Enable JavaScript to browse the safety documentation report.</noscript>\n\
         <script type=\"application/json\" id=\"report-data\">{}</script>\n\
         <script>{}</script></body></html>\n",
        include_str!("report.css"),
        script_data(&data),
        include_str!("report.js"),
    )?;
    Ok(())
}

fn script_data(json: &str) -> String {
    // Rustdoc and source snippets can contain HTML, including a closing script tag.
    json.replace('<', "\\u003c")
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn source_text_cannot_close_the_report_data_element() {
        let value = "</script><script>unexpected()</script>";
        let encoded = script_data(&serde_json::to_string(value).unwrap());
        assert!(!encoded.contains('<'));
        assert_eq!(serde_json::from_str::<String>(&encoded).unwrap(), value);
    }
}

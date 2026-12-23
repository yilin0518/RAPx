(() => {
  const reports = JSON.parse(document.getElementById("report-data").textContent);
  const report = document.getElementById("report");
  const svgNamespace = "http://www.w3.org/2000/svg";
  const memberGroups = {
    module: "Modules",
    struct: "Structs",
    enum: "Enums",
    union: "Unions",
    trait: "Traits",
    implementation: "Implementations",
    "foreign module": "Extern blocks",
    function: "Functions",
    "associated function": "Associated functions",
    method: "Methods",
    constant: "Constants",
    "associated constant": "Associated constants",
    static: "Statics",
  };
  const routes = new Map();
  const entries = [];
  let graphCount = 0;

  function node(tag, text, className) {
    const element = document.createElement(tag);
    if (text !== undefined) element.textContent = text;
    if (className) element.className = className;
    return element;
  }

  function codeBlock(text) {
    const block = node("pre");
    block.append(node("code", text));
    return block;
  }

  function link(label, href, code = false) {
    const anchor = node("a");
    anchor.href = href;
    if (code) anchor.append(node("code", label));
    else anchor.textContent = label;
    return anchor;
  }

  function position(location) {
    return location ? location.file + ":" + location.line + ":" + location.column : "Source location unavailable";
  }

  function countText(items, field) {
    const result = { present: 0, missing: 0, empty: 0, unavailable: 0 };
    for (const item of items) result[item[field].status]++;
    return result;
  }

  function reasonCount(calls) {
    const counts = countText(calls, "reason");
    const known = calls.length - counts.unavailable;
    return (known ? counts.present + " / " + known : "—")
      + (counts.unavailable ? " · " + counts.unavailable + " unavailable" : "");
  }

  function metric(label, value, detail) {
    const group = node("div");
    group.append(node("dt", label), node("dd", value, "value"));
    if (detail) group.append(node("dd", detail, "muted small"));
    return group;
  }

  function hasSafety(api) {
    return ["present", "empty"].includes(api.item.safety.status);
  }

  function isPublicUnsafe(api) {
    return Boolean(api?.public_api && api.is_unsafe);
  }

  function hasPublicUnsafe(entry) {
    return isPublicUnsafe(entry.api) || entry.children.some(hasPublicUnsafe);
  }

  function hasGap(api) {
    const docGap = api.public_api && (api.is_unsafe
      ? api.item.safety.status !== "present"
      : hasSafety(api));
    return docGap || api.calls.some(call => call.reason.status !== "present" || call.callee === null);
  }

  function safetyStatus(api) {
    let result = ["i", api.public_api ? "Safe API" : "Internal item", "neutral"];
    if (api.is_unsafe) {
      result = {
        present: ["✓", "# Safety present", "present"],
        missing: ["!", "# Safety missing", "attention"],
        empty: ["!", "# Safety empty", "attention"],
        unavailable: ["?", "# Safety unavailable", "neutral"],
      }[api.item.safety.status];
    } else if (api.public_api && hasSafety(api)) {
      result = ["!", "Unexpected # Safety", "attention"];
    }

    const [symbol, status, tone] = result;
    const details = node("details", undefined, "safety-status");
    const icon = node("summary", symbol, "safety-icon " + tone);
    icon.title = status;
    icon.setAttribute("aria-label", "Safety checks · " + status);
    const panel = node("div", undefined, "safety-panel");
    panel.append(node("strong", status));
    if (api.item.contract.length) panel.append(
      node("p", "RAPx built-in contract", "muted small"), codeBlock(api.item.contract.join("\n")),
    );
    details.append(icon, panel);
    return details;
  }

  function calleeCard(item, crate) {
    const card = node("section", undefined, "card");
    card.append(node("p", item.foreign_declaration ? "Unsafe FFI declaration" : "Called unsafe API", "muted small"));
    const title = node("h3");
    const target = crate.items.get(item.key);
    title.append(target
      ? link(item.path, target.route, true)
      : node("code", item.path));
    card.append(title);
    if (item.signature) card.append(codeBlock(item.signature));
    if (item.location) card.append(node("p", position(item.location), "muted small source-path"));
    card.append(node("p", {
      present: "# Safety",
      missing: item.foreign_declaration ? "No # Safety section on this declaration" : "# Safety missing",
      empty: "# Safety empty",
      unavailable: "Safety documentation unavailable",
    }[item.safety.status], item.safety.status === "present" ? "" : "attention"));
    if (item.inherited_from) card.append(contractOrigin(crate, item.inherited_from));
    if (item.safety.text) card.append(codeBlock(item.safety.text));
    if (item.contract.length) {
      card.append(node("p", "RAPx built-in contract", "muted small"), codeBlock(item.contract.join("\n")));
    }
    return card;
  }

  function sourceExcerpt(call) {
    const { first_line, last_call_line, lines } = call.excerpt;
    const fragment = node("div", undefined, "call-excerpt");
    const table = node("table");
    const callLine = call.location.line;
    table.setAttribute("aria-label", callLine === last_call_line
      ? "Source excerpt, call on line " + callLine
      : "Source excerpt, call on lines " + callLine + " to " + last_call_line);
    const rows = node("tbody");
    for (const [index, text] of lines.entries()) {
      const line = first_line + index;
      const row = node("tr", undefined, line >= callLine && line <= last_call_line ? "call-line" : "");
      const number = node("th", String(line), "source-line-number");
      number.scope = "row";
      const source = node("td", undefined, "source-line-text");
      source.append(node("code", text));
      row.append(number, source);
      rows.append(row);
    }
    table.append(rows);
    fragment.append(table);
    if (last_call_line >= first_line + lines.length) {
      fragment.append(node("p", "Call continues through line " + last_call_line, "muted small"));
    }
    return fragment;
  }

  function callCard(call) {
    const card = node("section", undefined, "card");
    card.append(node("h3", "Call site"), node("p", position(call.location), "muted small source-path"));
    card.append(node("p", {
      present: call.block_comment ? "SAFETY reason in the enclosing block" : "SAFETY reason present",
      missing: "SAFETY reason missing",
      empty: "SAFETY reason empty",
      unavailable: "SAFETY reason unavailable at this source location",
    }[call.reason.status], call.reason.status === "present" ? "" : "attention"));
    if (call.excerpt) card.append(sourceExcerpt(call));
    else if (call.source) card.append(codeBlock(call.source));
    const comment = call.reason_location;
    const excerpt = call.excerpt;
    if (call.reason.text) {
      const reasonVisible = excerpt && comment && comment.file === call.location.file
        && comment.line >= excerpt.first_line
        && comment.line + call.reason.text.split("\n").length <= excerpt.first_line + excerpt.lines.length;
      if (!reasonVisible) {
        const details = node("details");
        details.append(node("summary", "SAFETY comment"));
        if (comment) details.append(node("p", position(comment), "muted small source-path"));
        details.append(codeBlock(call.reason.text));
        card.append(details);
      }
    }
    return card;
  }

  function svg(tag, attributes = {}) {
    const element = document.createElementNS(svgNamespace, tag);
    for (const [name, value] of Object.entries(attributes)) element.setAttribute(name, value);
    return element;
  }

  function callGraph(api, crate, section) {
    const root = node("section", undefined, "card");
    const title = node("h3");
    title.append(node("code", api.item.path));
    root.append(node("p", "Current API", "muted small"), title);
    const graph = node("div", undefined, "graph");
    graph.setAttribute("role", "group");
    graph.setAttribute("aria-label", "Unsafe call sites from " + api.item.path);
    const arrowId = "rapx-arrow-" + ++graphCount;
    const drawing = svg("svg", {
      class: "edges", "aria-hidden": "true", fill: "none", stroke: "currentColor", "stroke-width": "1.5",
    });
    const defs = svg("defs");
    const marker = svg("marker", {
      id: arrowId, orient: "auto", markerUnits: "userSpaceOnUse",
      refX: 8, refY: 5, markerWidth: 10, markerHeight: 10,
    });
    marker.append(svg("path", { d: "M1 1L8 5 1 9", "stroke-linecap": "round", "stroke-linejoin": "round" }));
    defs.append(marker);
    drawing.append(defs);
    const edges = [];
    function connect(from, to, origin) {
      const line = svg("path", { "marker-end": "url(#" + arrowId + ")" });
      drawing.append(line);
      edges.push({ line, from, to, origin });
    }

    const groups = new Map();
    for (const call of api.calls) {
      // An unresolved call has no established callee identity to share with another site.
      const key = call.callee === null ? call : call.callee;
      if (!groups.has(key)) groups.set(key, []);
      groups.get(key).push(call);
    }

    const branches = node("div", undefined, "branches");
    for (const calls of groups.values()) {
      const branch = node("div", undefined, "branch");
      const sites = node("div", undefined, "call-sites");
      const callee = crate.data.callees[calls[0].callee];
      const target = callee ? calleeCard(callee, crate) : node("section", undefined, "card");
      if (!callee) target.append(node("h3", "Call target unresolved"));
      for (const call of calls) {
        const site = callCard(call);
        sites.append(site);
        connect(root, site, true);
        connect(site, target, false);
      }
      branch.append(sites, target);
      branches.append(branch);
    }
    graph.append(drawing, root, branches);
    section.append(graph);

    function redraw() {
      const bounds = graph.getBoundingClientRect();
      if (!bounds.width || !bounds.height) return;
      drawing.setAttribute("viewBox", "0 0 " + bounds.width + " " + bounds.height);
      const orientation = getComputedStyle(graph).getPropertyValue("--orientation").trim();
      for (const { line, from, to, origin } of edges) {
        const left = from.getBoundingClientRect();
        const right = to.getBoundingClientRect();
        const x1 = left.right - bounds.left + 4;
        const x2 = right.left - bounds.left - 4;
        const y1 = left.top - bounds.top + left.height / 2;
        const y2 = right.top - bounds.top + right.height / 2;
        if (orientation !== "horizontal" && origin) {
          const center = left.left - bounds.left + left.width / 2;
          const bottom = left.bottom - bounds.top + 4;
          const turnY = bottom + 7;
          const gutter = x2 - 8;
          line.setAttribute("d", ["M", center, bottom, "V", turnY, "H", gutter, "V", y2, "H", x2].join(" "));
        } else if (orientation === "stacked") {
          const end = right.right - bounds.left + 4;
          const gutter = Math.max(x1, end) + 10;
          line.setAttribute("d", ["M", x1, y1, "H", gutter, "V", y2, "H", end].join(" "));
        } else {
          const middle = (x1 + x2) / 2;
          line.setAttribute("d", ["M", x1, y1, "C", middle, y1, middle, y2, x2, y2].join(" "));
        }
      }
    }

    const resize = new ResizeObserver(redraw);
    resize.observe(graph);
    for (const card of graph.querySelectorAll(".card")) resize.observe(card);
    graph.addEventListener("toggle", redraw, true);
    return () => resize.disconnect();
  }

  function crateOverview(crate) {
    const unsafeApis = crate.apis.filter(isPublicUnsafe);
    const unsafeDocs = unsafeApis.filter(api => api.item.safety.status === "present").length;
    const unexpected = crate.apis.filter(api => api.public_api && !api.is_unsafe && hasSafety(api)).length;
    const calls = crate.apis.flatMap(api => api.calls);
    const unsafeCalls = crate.apis.filter(api => api.is_unsafe).flatMap(api => api.calls);
    const resolved = calls.filter(call => call.callee !== null).length;
    const unavailableDocs = crate.callees.filter(callee => callee.safety.status === "unavailable").length;
    const overview = node("dl", undefined, "overview");
    overview.append(
      metric("Public unsafe APIs with # Safety", unsafeDocs + " / " + unsafeApis.length, unexpected + " safe APIs with # Safety"),
      metric("Calls with a SAFETY reason", reasonCount(calls), "Inside unsafe APIs " + reasonCount(unsafeCalls)),
      metric("Resolved unsafe calls", resolved + " / " + calls.length, unavailableDocs + " distinct callees with documentation unavailable"),
    );
    return overview;
  }

  function crateTree(data, index) {
    const crate = { data, route: "#crate-" + (index + 1), items: new Map() };
    const root = {
      crate, route: crate.route, name: data.crate_name, kind: "crate", children: [],
    };
    routes.set(root.route, root);
    for (const api of data.apis) {
      let parent = root;
      for (const item of [...api.parents, api.item]) {
        let entry = crate.items.get(item.key);
        if (!entry) {
          entry = {
            crate, parent, name: item.name, kind: item.kind, children: [],
            route: crate.route + "/" + item.key,
            path: (parent.path || parent.name) + "::" + item.name,
            scope: data.scopes[item.key],
          };
          parent.children.push(entry);
          crate.items.set(item.key, entry);
          routes.set(entry.route, entry);
        }
        parent = entry;
      }
      parent.api = api;
      parent.gap = hasGap(api);
      parent.searchText = (parent.path + " " + api.item.path).toLowerCase();
    }
    for (const entry of [root, ...crate.items.values()]) {
      entry.children.sort((a, b) =>
        Number(b.children.length > 0) - Number(a.children.length > 0)
        || a.name.localeCompare(b.name) || a.route.localeCompare(b.route));
    }
    return root;
  }

  function treeRow(entry) {
    const row = node("li", undefined, "directory-item");
    const label = node("span", undefined, "directory-label");
    const anchor = link(entry.name, entry.route, true);
    anchor.title = entry.api?.item.path || entry.path || entry.name;
    label.append(anchor);
    if (entry.api?.is_unsafe) label.append(node("span", "unsafe", "tree-unsafe"));
    if (entry.gap) {
      const gap = node("span", undefined, "gap-dot");
      gap.title = "Safety documentation or call-site gaps";
      gap.setAttribute("role", "img");
      gap.setAttribute("aria-label", gap.title);
      label.append(gap);
    }
    entry.row = row;
    entry.link = anchor;
    entries.push(entry);
    if (entry.children.length) {
      const folder = node("details");
      const summary = node("summary");
      const children = node("ul");
      summary.append(label);
      children.append(...entry.children.map(treeRow));
      folder.append(summary, children);
      row.append(folder);
      entry.folder = folder;
    } else {
      row.append(label);
    }
    return row;
  }

  function breadcrumbs(entry) {
    const nav = node("nav", undefined, "breadcrumbs");
    nav.setAttribute("aria-label", "Breadcrumb");
    const parts = node("ol");
    for (let part = entry.parent; part; part = part.parent) {
      const crumb = node("li");
      crumb.append(link(part.name, part.route, true));
      parts.prepend(crumb);
    }
    nav.append(parts);
    return nav;
  }

  function slug(text) {
    return text.toLowerCase().trim().replace(/[^\p{L}\p{N}_-]+/gu, "-").replace(/^-+|-+$/g, "");
  }

  function fragment(href) {
    try { return decodeURIComponent(href.slice(1)); }
    catch { return href.slice(1); }
  }

  function pageSections(entry) {
    const used = new Set();
    const sections = [];
    return {
      sections,
      register(element, base, title) {
        let id = base || "section";
        for (let suffix = 1; used.has(id); suffix++) id = base + "-" + suffix;
        used.add(id);
        element.id = entry.route.slice(1) + "/" + id;
        const href = "#" + element.id;
        if (title) sections.push({ title, href });
        return href;
      },
    };
  }

  function appendDocumentation(page, documentation, index, prefix = "") {
    if (!documentation.html) {
      page.append(node("p", "No Rustdoc text available.", "muted"));
      return;
    }
    const prose = node("div", undefined, "documentation");
    // The Rust renderer escapes raw HTML and restricts link destinations.
    prose.innerHTML = documentation.html;
    const local = new Map();
    for (const heading of prose.querySelectorAll("h2, h3, h4, h5, h6, [id]")) {
      const base = heading.id || slug(heading.textContent);
      const title = /^H[23]$/.test(heading.tagName) ? heading.textContent : "";
      const href = index.register(heading, prefix + base, title);
      if (!local.has(base)) local.set(base, href);
      local.set(fragment(href).split("/").pop().slice(prefix.length), href);
    }
    for (const anchor of prose.querySelectorAll('a[href^="#"]')) {
      const href = local.get(fragment(anchor.getAttribute("href")));
      if (href) anchor.href = href;
      else anchor.removeAttribute("href");
    }
    page.append(prose);
  }

  function addSection(page, index, title, id = slug(title)) {
    const section = node("section", undefined, "page-section");
    const heading = node("h2", title);
    index.register(heading, id, title);
    section.append(heading);
    page.append(section);
    return section;
  }

  function pageIndex(sections) {
    const nav = node("nav", undefined, "page-index");
    nav.setAttribute("aria-label", "On this page");
    const list = node("ul");
    for (const { title, href } of sections) {
      const item = node("li");
      item.append(link(title, href));
      list.append(item);
    }
    nav.append(node("strong", "On this page"), list);
    return nav;
  }

  function contractOrigin(crate, origin, label = "Safety contract declared by") {
    const line = node("p", label + " ", "muted small");
    const entry = crate.items.get(origin.key);
    line.append(entry ? link(origin.path, entry.route, true) : node("code", origin.path));
    return line;
  }

  function appendMembers(page, entry, index) {
    const groups = new Map();
    for (const child of entry.children) {
      if (publicUnsafe.checked && !hasPublicUnsafe(child)) continue;
      const title = memberGroups[child.kind] || "Other items";
      if (!groups.has(title)) groups.set(title, []);
      groups.get(title).push(child);
    }
    for (const [title, children] of groups) {
      const section = addSection(page, index, title);
      const rows = node("ul", undefined, "members");
      for (const child of children) {
        const row = node("li");
        const title = link(child.name, child.route, true);
        row.append(title);
        if (child.api?.is_unsafe) row.append(node("span", "unsafe", "tree-unsafe"));
        const summary = (child.api || child.scope)?.documentation.summary;
        if (summary) row.append(node("p", summary, "muted"));
        rows.append(row);
      }
      section.append(rows);
    }
  }

  const sidebar = node("aside", undefined, "sidebar");
  const directory = node("nav", undefined, "directory");
  directory.setAttribute("aria-label", "API directory");
  const tree = node("ul", undefined, "tree");
  const content = node("main", undefined, "content");
  content.id = "content";
  content.tabIndex = -1;
  const identity = node("p", undefined, "identity");
  identity.append(node("strong", "RAPx"), node("span", "Safety documentation"));
  const filters = node("div", undefined, "filters");
  const search = node("input");
  search.type = "search";
  search.placeholder = "Find an API";
  search.setAttribute("aria-label", "Find an API by name or path");
  const publicUnsafeLabel = node("label");
  const publicUnsafe = node("input");
  publicUnsafe.type = "checkbox";
  publicUnsafeLabel.append(publicUnsafe, document.createTextNode(" Public unsafe APIs only"));
  const gapsLabel = node("label");
  const gaps = node("input");
  gaps.type = "checkbox";
  gapsLabel.append(gaps, document.createTextNode(" Show gaps only"));
  const noMatches = node("p", "No matching APIs.", "muted small");
  noMatches.hidden = true;
  noMatches.setAttribute("role", "status");
  filters.append(search, publicUnsafeLabel, gapsLabel);
  const roots = reports.map(crateTree);
  tree.append(...roots.map(treeRow));
  directory.append(tree, noMatches);
  sidebar.append(identity, filters, directory);
  report.append(sidebar, content);

  let current;
  let clearGraph;
  let expandedBeforeFilter;

  function filterDirectory() {
    const query = search.value.trim().toLowerCase();
    const active = query || gaps.checked || publicUnsafe.checked;
    if (active && !expandedBeforeFilter) {
      expandedBeforeFilter = new Map(entries.filter(entry => entry.folder)
        .map(entry => [entry, entry.folder.open]));
    }
    function filter(entry) {
      const hasVisibleChild = entry.children.map(filter).some(Boolean);
      const matches = !active
        || Boolean(entry.api && entry.searchText.includes(query)
          && (!gaps.checked || entry.gap) && (!publicUnsafe.checked || isPublicUnsafe(entry.api)));
      entry.row.hidden = !matches && !hasVisibleChild;
      if (active && entry.folder) entry.folder.open = hasVisibleChild;
      return !entry.row.hidden;
    }
    noMatches.hidden = roots.map(filter).some(Boolean);
    if (!active && expandedBeforeFilter) {
      for (const [entry, open] of expandedBeforeFilter) entry.folder.open = open;
      expandedBeforeFilter = undefined;
      reveal(current);
    }
  }

  function reveal(entry) {
    for (let part = entry; part; part = part.parent) {
      if (part.folder && !part.row.hidden) part.folder.open = true;
    }
  }

  function render(entry) {
    clearGraph?.();
    clearGraph = undefined;
    const { crate, api, scope } = entry;
    const page = node("article", undefined, "page");
    const index = pageSections(entry);
    const header = node("header", undefined, "page-header");
    if (entry.parent) header.append(breadcrumbs(entry));
    const kind = (api?.is_unsafe ? "unsafe " : "") + (api?.item.foreign_declaration ? "FFI declaration" : entry.kind);
    const category = [kind[0].toUpperCase() + kind.slice(1)];
    if (api) {
      category.push(api.public_api ? "Public API" : api.item.inherited_from ? "Trait implementation" : "Internal item");
    }
    const title = node("h1");
    title.append(node("code", entry.name));
    const heading = node("div", undefined, "api-heading");
    const checks = api && safetyStatus(api);
    heading.append(title);
    if (checks) heading.append(checks);
    header.append(node("p", category.join(" · "), "category"), heading);
    const info = api?.item || scope;
    if (info?.signature) {
      const signature = codeBlock(info.signature);
      signature.className = "signature";
      header.append(signature);
    }
    if (info?.location) header.append(node("p", position(info.location), "muted small source-path"));
    const origin = api?.item.inherited_from;
    if (origin && !api.trait_documentation) header.append(contractOrigin(crate, origin));
    page.append(header);

    if (!entry.parent) {
      const data = crate.data;
      const details = [data.crate_types.join(", "), data.target, "features " + (data.features.join(", ") || "none")];
      if (data.package !== data.crate_name) details.unshift(data.package);
      header.append(node("p", details.join(" · "), "muted small"));
      page.append(crateOverview(data));
      if (data.documentation.html) appendDocumentation(page, data.documentation, index);
    } else if (api || scope?.documentation.html) {
      appendDocumentation(page, (api || scope).documentation, index);
    }
    if (api?.trait_documentation) {
      const section = addSection(page, index, "Trait declaration");
      section.append(contractOrigin(crate, origin, "Declared by"));
      appendDocumentation(section, api.trait_documentation, index, "trait-");
    }
    appendMembers(page, entry, index);

    if (checks) index.register(checks, "safety-checks");
    if (api?.calls.length) {
      const section = addSection(page, index, "Unsafe calls", "unsafe-calls");
      section.append(node("p", "SAFETY reasons " + reasonCount(api.calls), "muted"));
      clearGraph = callGraph(api, crate, section);
    }
    if (index.sections.length) header.after(pageIndex(index.sections));
    document.title = entry.name + " · RAPx Safety Documentation";
    content.replaceChildren(page);
  }

  function route() {
    const [crate, item] = window.location.hash.split("/");
    const entry = routes.get(crate + "/" + item) || routes.get(crate) || roots[0];
    if (!entry) return;
    const changed = current !== entry;
    if (changed) {
      const first = !current;
      current?.link.removeAttribute("aria-current");
      current = entry;
      entry.link.setAttribute("aria-current", "page");
      reveal(entry);
      render(entry);
      if (!first) content.focus({ preventScroll: true });
    }
    const target = document.getElementById(fragment(window.location.hash));
    if (target) {
      if (target.classList.contains("safety-status")) target.open = true;
      target.scrollIntoView();
    }
    else if (changed) window.scrollTo(0, 0);
  }

  search.addEventListener("input", filterDirectory);
  gaps.addEventListener("change", filterDirectory);
  publicUnsafe.addEventListener("change", () => {
    filterDirectory();
    if (current?.parent && publicUnsafe.checked && !hasPublicUnsafe(current)) {
      window.location.hash = current.crate.route;
    } else if (current?.children.length) {
      render(current);
    }
  });
  window.addEventListener("hashchange", route);
  route();
})();

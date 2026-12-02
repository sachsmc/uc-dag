// Assembles _site/ from the Verso book and (optionally) the doc-gen4 API reference.
//   node scripts/assemble-web.mjs [book-dir] [api-dir | --no-api]
import { cpSync, existsSync, lstatSync, mkdirSync, readFileSync, readdirSync, rmSync, writeFileSync } from "node:fs";
import { dirname, join, relative, resolve, sep } from "node:path";
import { fileURLToPath } from "node:url";

const root = dirname(dirname(fileURLToPath(import.meta.url)));
const escape = s => s.replaceAll("&", "&amp;").replaceAll("<", "&lt;").replaceAll('"', "&quot;");
export function files(dir) {
  return readdirSync(dir, { withFileTypes: true }).flatMap(e => e.isDirectory() ? files(join(dir, e.name)) : [join(dir, e.name)]);
}

function cleanOutput(path) {
  const target = resolve(path);
  if (target !== join(root, "_site")) throw new Error("Refusing to clear a path outside the website output");
  if (existsSync(target) && lstatSync(target).isSymbolicLink()) throw new Error("Website output must not be a symlink");
  rmSync(target, { recursive: true, force: true });
  mkdirSync(target);
}

function relativeAsset(page, target, html) {
  const url = new URL(relative(join(root, "_site"), page).split(sep).join("/"), "https://site.invalid/");
  const base = new URL(html.match(/<base\b[^>]*href="([^"]*)"/i)?.[1] || url.href, url);
  const baseDir = base.pathname.endsWith("/") ? base.pathname : dirname(base.pathname);
  const path = relative(baseDir, "/" + target).split(sep).join("/") || ".";
  return target.endsWith("/") && !path.endsWith("/") ? path + "/" : path;
}

// Verso embeds the goal state after every tactic step. The proofs here work with large
// sums over the binary cube, so those states run to tens of kilobytes each and pages to
// tens of megabytes. States above the limit are replaced by a short note; smaller ones
// are kept, so short proofs can still be stepped through on the page.
export const TACTIC_STATE_LIMIT = 20000;
const OMITTED = '<span class="tactic-state-omitted">This goal state is too large for the website. ' +
  "Open the file in a Lean editor to see it.</span>";
export function slimTacticStates(html, limit = TACTIC_STATE_LIMIT) {
  const open = '<span class="tactic-state">';
  const tag = /<span\b|<\/span>/g;
  let out = "", from = 0, kept = 0, dropped = 0;
  for (let start = html.indexOf(open); start !== -1; start = html.indexOf(open, from)) {
    tag.lastIndex = start;
    let depth = 0, end = -1;
    for (let m = tag.exec(html); m; m = tag.exec(html)) {
      depth += m[0] === "</span>" ? -1 : 1;
      if (depth === 0) { end = m.index + m[0].length; break; }
    }
    if (end === -1) throw new Error("Unbalanced tactic state in Verso output");
    if (end - start > limit) { out += html.slice(from, start) + open + OMITTED + "</span>"; dropped++; }
    else { out += html.slice(from, end); kept++; }
    from = end;
  }
  return { html: out + html.slice(from), kept, dropped };
}

const BOOK_ROUTES = { Guide: "guide", Scope: "scope" };
const RESOURCES = ["README.md", "docs/prose-style.md", "UCConstraints/Test/Smoke.lean", "literate.toml",
  "lake-manifest.json", "lean-toolchain"];
const DEPENDENCIES = "Mathlib|Init|Lean|Std|Lake|Batteries|Aesop|Qq|ProofWidgets|ImportGraph|LeanSearchClient|Plausible";

// The shared design of the project website (site/theme/ at the repository root): colours,
// fonts and the light / dark / auto control used by all three sites.
const THEME = join(root, "..", "site", "theme");
const themeFile = name => readFileSync(join(THEME, name), "utf8");
// Sets the colour mode before the page is painted, so dark mode does not flash white.
const themeInit = () => `<script>${themeFile("theme-init.js").trim()}</script>`;
const withThemeInit = html => html.includes("data-uc-theme-init") ? html :
  html.replace(/<head\b[^>]*>/i, head => `${head}${themeInit().replace("<script>", "<script data-uc-theme-init>")}`);

function splitSelectors(list) {
  const parts = [];
  let depth = 0, start = 0;
  for (let i = 0; i < list.length; i++) {
    if (list[i] === "(") depth++;
    else if (list[i] === ")") depth--;
    else if (list[i] === "," && depth === 0) { parts.push(list.slice(start, i)); start = i + 1; }
  }
  parts.push(list.slice(start));
  return parts.map(s => s.trim()).filter(Boolean);
}

// Verso's literate.css switches to its dark palette with @media (prefers-color-scheme: dark).
// The website lets the reader override the system setting, so those rules are rewritten to
// apply under :root[data-theme="dark"] instead (navigation.css then maps them onto the
// shared palette).
export function scopeDarkMedia(css, scope = ':root[data-theme="dark"]') {
  const open = /@media\s*\(\s*prefers-color-scheme\s*:\s*dark\s*\)\s*\{/g;
  let out = "", from = 0;
  for (let m = open.exec(css); m; m = open.exec(css)) {
    let depth = 1, i = open.lastIndex;
    for (; i < css.length && depth > 0; i++) {
      if (css[i] === "{") depth++;
      else if (css[i] === "}") depth--;
    }
    if (depth !== 0) throw new Error("Unbalanced braces in a prefers-color-scheme block");
    const inner = css.slice(open.lastIndex, i - 1).replace(/\/\*[\s\S]*?\*\//g, "");
    if (inner.includes("@")) throw new Error("Nested at-rule in a prefers-color-scheme block");
    const scoped = inner.replace(/([^{}]+)\{([^{}]*)\}/g, (_, selectors, body) => {
      const list = splitSelectors(selectors).map(s =>
        s === ":root" ? scope : s.startsWith(":root") ? scope + s.slice(5) : `${scope} ${s}`);
      return `${list.join(",\n")} {${body}}\n`;
    });
    out += css.slice(from, m.index) + scoped;
    from = i;
    open.lastIndex = i;
  }
  return out + css.slice(from);
}

// doc-gen4's own colour-scheme script stores "system" and runs a picker of its own. It is
// replaced by one that only follows the shared preference, in the navigation frame too.
const DOCGEN_COLOR_SCHEME = `// Replaced by lean/scripts/assemble-web.mjs. The colour mode is chosen in the top bar
// (site/theme/theme.js); this keeps doc-gen4's navigation frame in step with it.
const apply = () => {
  let t = null;
  try { t = localStorage.getItem("theme"); } catch (e) { /* storage disabled */ }
  if (t === "system") t = "auto";
  const mode = t === "light" || t === "dark" ? t : (matchMedia("(prefers-color-scheme: dark)").matches ? "dark" : "light");
  document.documentElement.setAttribute("data-theme", mode);
  document.documentElement.setAttribute("data-bs-theme", mode);
};
apply();
addEventListener("storage", apply);
matchMedia("(prefers-color-scheme: dark)").addEventListener("change", apply);
`;

function page(title, depth, body) {
  const up = "../".repeat(depth);
  return `<!doctype html><html lang="en"><head><meta charset="utf-8"><meta name="viewport" content="width=device-width">` +
    `${themeInit()}<title>${escape(title)} · UC model</title><link rel="stylesheet" href="${up}navigation.css"><script src="${up}navigation.js" defer></script></head>` +
    `<body><main class="uc-plain">${body}</main></body></html>`;
}

export async function assemble(book, api, record = {}) {
  if (!existsSync(join(book, "index.html"))) throw new Error("The Verso book is required");
  if (api && !existsSync(join(api, "index.html"))) throw new Error(`No API reference at ${api}`);
  const site = join(root, "_site");
  cleanOutput(site);
  cpSync(book, site, { recursive: true });
  // The shared theme goes in front of the book's own top-bar code and styles.
  writeFileSync(join(site, "navigation.css"),
    themeFile("tokens.css") + "\n" + readFileSync(join(root, "site-assets", "navigation.css"), "utf8"));
  writeFileSync(join(site, "navigation.js"),
    themeFile("theme.js") + "\n" + readFileSync(join(root, "site-assets", "navigation.js"), "utf8"));
  const literateCss = join(site, "literate.css");
  if (existsSync(literateCss)) writeFileSync(literateCss, scopeDarkMedia(readFileSync(literateCss, "utf8")));

  // Book pages: drop oversized goal states; set the colour mode before first paint.
  let kept = 0, dropped = 0;
  for (const file of files(site).filter(x => x.endsWith(".html"))) {
    const slim = slimTacticStates(readFileSync(file, "utf8"));
    kept += slim.kept; dropped += slim.dropped;
    writeFileSync(file, withThemeInit(slim.html));
  }
  console.log(`Goal states: kept ${kept}, replaced ${dropped} larger than ${TACTIC_STATE_LIMIT / 1000} kB.`);

  // Chapters with their own route get a redirect at the module path too.
  for (const [module, route] of Object.entries(BOOK_ROUTES)) {
    const dir = join(site, "UCConstraints", module);
    mkdirSync(dir, { recursive: true });
    writeFileSync(join(dir, "index.html"), `<!doctype html><html lang="en"><head><meta charset="utf-8"><meta http-equiv="refresh" content="0;url=../../${route}/"><title>${module}</title></head><body><a href="../../${route}/">Open ${module}</a></body></html>`);
  }

  if (api) {
    cpSync(api, join(site, "docs"), { recursive: true });
    for (const file of files(join(site, "docs")).filter(x => x.endsWith(".trace") || x.endsWith(".hash"))) rmSync(file);
    writeFileSync(join(site, "docs", "color-scheme.js"), DOCGEN_COLOR_SCHEME);
    for (const file of files(join(site, "docs")).filter(x => x.endsWith(".html"))) {
      let html = withThemeInit(readFileSync(file, "utf8"));
      const rel = relative(join(site, "docs"), file).split(sep).join("/");
      // Every page gets the shared styles; the navigation frame (navbar.html) gets no top bar.
      const scriptTag = rel === "navbar.html" ? "" : `<script src="${relativeAsset(file, "navigation.js", html)}" defer></script>`;
      html = html.replace(/<\/head>/i, `<link rel="stylesheet" href="${relativeAsset(file, "navigation.css", html)}">${scriptTag}</head>`);
      // "source" links of project modules point to the literate chapter.
      const module = rel.replace(/\.html$/, "");
      if (module === "UCConstraints" || module.startsWith("UCConstraints/")) {
        const name = module.split("/")[1];
        const chapter = BOOK_ROUTES[name] ? BOOK_ROUTES[name] + "/" : module + "/";
        const target = module.startsWith("UCConstraints/Test/") ? "resources/Smoke.lean" : chapter;
        html = html.replace(/<a href="#">source<\/a>/g, `<a href="${relativeAsset(file, target, html)}">source (literate chapter)</a>`);
      }
      // Dependency modules are not documented here; link to the Mathlib documentation.
      const pageUrl = new URL(relative(site, file).split(sep).join("/"), "https://site.invalid/");
      const baseUrl = new URL(html.match(/<base\b[^>]*href="([^"]*)"/i)?.[1] || pageUrl.href, pageUrl);
      html = html.replace(/\bhref="([^"]+)"/g, (whole, href) => {
        const target = new URL(href.replaceAll("&amp;", "&"), baseUrl);
        if (target.origin !== pageUrl.origin) return whole;
        // The smoke test is not documented; prose mentioning it links to the source file.
        if (target.pathname === "/docs/UCConstraints/Test/Smoke.html") {
          return `href="${relativeAsset(file, "resources/Smoke.lean", html)}"`;
        }
        const dependency = target.pathname.match(new RegExp(`^/docs/((?:${DEPENDENCIES})(?:/[^?#]*)?\\.html)$`));
        if (dependency) return `href="https://leanprover-community.github.io/mathlib4_docs/${dependency[1]}${target.search}${target.hash}"`;
        return whole;
      });
      writeFileSync(file, html);
    }
  }

  const resources = join(site, "resources");
  mkdirSync(resources, { recursive: true });
  const listed = [];
  for (const path of RESOURCES) {
    const name = path.split("/").at(-1);
    cpSync(join(root, path), join(resources, name));
    listed.push(name);
  }
  writeFileSync(join(resources, "build.json"), JSON.stringify(record, null, 2) + "\n");
  listed.push("build.json");
  writeFileSync(join(resources, "index.html"), page("Resources", 1,
    `<h1>Sources and build record</h1><p>The book is generated from the Lean sources in <code>lean/</code>. ` +
    `<code>Smoke.lean</code> prints the logical dependencies of the main theorems; <code>build.json</code> records the ` +
    `toolchain and the result of that audit for this build.</p><ul>` +
    listed.map(n => `<li><a href="${escape(n)}">${escape(n)}</a></li>`).join("") + `</ul>`));
  writeFileSync(join(site, ".nojekyll"), "");
}

if (process.argv[1] && resolve(process.argv[1]) === fileURLToPath(import.meta.url)) {
  const recordPath = join(root, ".lake/build/website-build.json");
  const record = existsSync(recordPath) ? JSON.parse(readFileSync(recordPath, "utf8")) : {};
  const apiArg = process.argv[3] || ".lake/build/project-api/doc";
  await assemble(resolve(process.argv[2] || ".lake/build/literate-html"), apiArg === "--no-api" ? null : resolve(apiArg), record);
}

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

function page(title, depth, body) {
  const up = "../".repeat(depth);
  return `<!doctype html><html lang="en"><head><meta charset="utf-8"><meta name="viewport" content="width=device-width">` +
    `<title>${escape(title)} · UC model</title><link rel="stylesheet" href="${up}navigation.css"><script src="${up}navigation.js" defer></script></head>` +
    `<body><main class="uc-plain">${body}</main></body></html>`;
}

export async function assemble(book, api, record = {}) {
  if (!existsSync(join(book, "index.html"))) throw new Error("The Verso book is required");
  if (api && !existsSync(join(api, "index.html"))) throw new Error(`No API reference at ${api}`);
  const site = join(root, "_site");
  cleanOutput(site);
  cpSync(book, site, { recursive: true });
  for (const name of ["navigation.js", "navigation.css"]) cpSync(join(root, "site-assets", name), join(site, name));

  // Book pages: drop oversized goal states.
  let kept = 0, dropped = 0;
  for (const file of files(site).filter(x => x.endsWith(".html"))) {
    const slim = slimTacticStates(readFileSync(file, "utf8"));
    kept += slim.kept; dropped += slim.dropped;
    writeFileSync(file, slim.html);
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
    for (const file of files(join(site, "docs")).filter(x => x.endsWith(".html"))) {
      let html = readFileSync(file, "utf8");
      const rel = relative(join(site, "docs"), file).split(sep).join("/");
      if (rel !== "navbar.html") {
        html = html.replace(/<\/head>/i, `<link rel="stylesheet" href="${relativeAsset(file, "navigation.css", html)}"><script src="${relativeAsset(file, "navigation.js", html)}" defer></script></head>`);
      }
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

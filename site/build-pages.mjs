// Assembles the GitHub Pages site of the whole project into _pages/:
//
//   _pages/index.html   the overview page, rendered from the top-level README.md
//   _pages/tour/        the interactive grand tour: site/tour.md around the display in
//                       disseminate/probability-tour/probability-tour.html
//   _pages/r/           the pkgdown site of the R package (committed in r-pkg/docs/)
//   _pages/lean/        the Lean book and its API reference (lean/_site/, built by
//                       lean/build-web.sh)
//   _pages/assets/      the shared theme (site/theme/)
//
// It is deployed to https://sachsmc.github.io/uc-dag/ by .github/workflows/pages.yml.
//
//   node site/build-pages.mjs                 assemble (needs pandoc on PATH, or $PANDOC)
//   node site/build-pages.mjs --serve [port]  assemble, then serve _pages/ for a preview
import { spawnSync } from "node:child_process";
import { cpSync, existsSync, mkdirSync, readFileSync, readdirSync, rmSync, statSync, writeFileSync } from "node:fs";
import { createServer } from "node:http";
import { dirname, extname, join, normalize, relative, resolve, sep } from "node:path";
import { fileURLToPath } from "node:url";

const repo = dirname(dirname(fileURLToPath(import.meta.url)));
const out = join(repo, "_pages");
const theme = join(repo, "site", "theme");
const REPOSITORY = "https://github.com/sachsmc/uc-dag";
const BRANCH = "master";
const escape = s => s.replaceAll("&", "&amp;").replaceAll("<", "&lt;").replaceAll(">", "&gt;").replaceAll('"', "&quot;");
const files = dir => readdirSync(dir, { withFileTypes: true })
  .flatMap(e => e.isDirectory() ? files(join(dir, e.name)) : [join(dir, e.name)]);

// ---------------------------------------------------------------------- inputs
const pkgdown = join(repo, "r-pkg", "docs");
const lean = join(repo, "lean", "_site");
for (const [dir, how] of [[pkgdown, "Rscript -e 'pkgdown::build_site()' in r-pkg/"], [lean, "lean/build-web.sh"]]) {
  if (!existsSync(join(dir, "index.html"))) throw new Error(`Missing ${relative(repo, dir)}/index.html; build it with ${how}`);
}

// ------------------------------------------------------- README → overview HTML
function renderMarkdown(file) {
  const pandoc = process.env.PANDOC || "pandoc";
  const run = spawnSync(pandoc, ["--from", "gfm+tex_math_dollars", "--to", "html5", "--mathml", "--wrap", "none",
    file], { encoding: "utf8" });
  if (run.error) throw new Error(`Could not run pandoc (${pandoc}): ${run.error.message}`);
  if (run.status !== 0) throw new Error(`pandoc failed:\n${run.stderr}`);
  return run.stdout;
}

function renderReadme() {
  let html = renderMarkdown(join(repo, "README.md"));
  // The page has its own title; drop the README's first heading.
  html = html.replace(/^\s*<h1\b[^>]*>[\s\S]*?<\/h1>\s*/, "");
  // Relative links point into the repository. The two documentation sites are part of
  // this website; everything else is linked on GitHub.
  html = html.replace(/\bhref="([^"]*)"/g, (whole, href) => {
    if (!href || href.startsWith("#") || /^[a-z][a-z0-9+.-]*:/i.test(href)) return whole;
    const [path, hash = ""] = href.split("#");
    const clean = normalize(path).replace(/\\/g, "/").replace(/^\.\//, "").replace(/\/$/, "");
    const anchor = hash ? `#${hash}` : "";
    if (clean === "lean" || clean === "lean/README.md") return `href="lean/${anchor}"`;
    if (clean === "r-pkg" || clean === "r-pkg/README.md") return `href="r/${anchor}"`;
    const local = join(repo, clean);
    if (!existsSync(local)) throw new Error(`README.md links to a missing path: ${href}`);
    const kind = statSync(local).isDirectory() ? "tree" : "blob";
    return `href="${REPOSITORY}/${kind}/${BRANCH}/${clean}${anchor}"`;
  });
  return html;
}

function overviewPage(readme) {
  const init = readFileSync(join(theme, "theme-init.js"), "utf8").trim();
  const description = "The marginal constraints of the unrelated confounding graph (Evans 2012): " +
    "exact equivalences proved in Lean 4, and an R package with certified membership checks and ATE bounds.";
  return `<!doctype html>
<html lang="en">
<head>
<meta charset="utf-8">
<meta name="viewport" content="width=device-width, initial-scale=1">
<script>${init}</script>
<title>The unrelated confounding model</title>
<meta name="description" content="${escape(description)}">
<link rel="stylesheet" href="assets/tokens.css">
<link rel="stylesheet" href="assets/landing.css">
<link rel="stylesheet" href="assets/tour.css">
<script src="assets/theme.js" defer></script>
</head>
<body>
<header class="uc-topbar">
  <a class="uc-brand" href="./">Unrelated confounding</a>
  <div class="uc-tools" id="uc-tools">
    <div class="uc-switcher" role="navigation" aria-label="Project sites"><a href="./" aria-current="page">Overview</a><a href="r/">R package</a><a href="lean/">Lean book</a></div>
  </div>
</header>
<main class="uc-landing">
  <section class="uc-hero">
    <p class="uc-eyebrow">Evans (2012), Figure 3</p>
    <h1>The unrelated confounding model</h1>
    <p class="uc-lead">Which joint distributions of three observed variables can the unrelated confounding graph produce? Exact equivalences are proved in Lean&nbsp;4; an R package decides membership and bounds the average treatment effect, with certificates.</p>
    <div class="uc-cards">
      <a class="uc-card" href="r/">
        <span class="uc-card-kicker">R package</span>
        <span class="uc-card-title"><code>ucbinary</code></span>
        <span class="uc-card-text">Certified membership checks and ATE bounds for binary distributions, with vignettes and a function reference.</span>
        <span class="uc-card-more">Open the package site →</span>
      </a>
      <a class="uc-card" href="lean/">
        <span class="uc-card-kicker">Lean 4 book</span>
        <span class="uc-card-title"><code>UCConstraints</code></span>
        <span class="uc-card-text">The proofs, written as a literate book: response types, cut inequalities, the cross-ratio law, the ATE.</span>
        <span class="uc-card-more">Read the book →</span>
      </a>
      <a class="uc-card uc-card-wide" href="tour/">
        <span class="uc-card-kicker">Interactive</span>
        <span class="uc-card-title">A grand tour of the models</span>
        <span class="uc-card-text">See which data each causal graph allows, and where they differ. No background needed.</span>
        <span class="uc-card-more">Take the tour →</span>
      </a>
    </div>
  </section>
  <article class="uc-readme">
${readme}
  </article>
</main>
<footer class="uc-footer">
  Source: <a href="${REPOSITORY}">${REPOSITORY.replace("https://", "")}</a>. This page is generated from the repository's <code>README.md</code>.
</footer>
<script>
document.addEventListener("DOMContentLoaded", function () {
  if (!window.UCTheme) return;
  var tools = document.getElementById("uc-tools");
  tools.replaceChildren(UCTheme.switcher(new URL("./", location.href), "Overview"), UCTheme.githubLink(), UCTheme.toggle());
});
</script>
</body>
</html>
`;
}

// ------------------------------------------------------------- the grand tour page
// The display is a self-contained element and script; probability-tour.R generates them
// inside a standalone page, from which they are cut here.
function tourDisplay() {
  const source = join(repo, "disseminate", "probability-tour", "probability-tour.html");
  const html = readFileSync(source, "utf8");
  const start = html.indexOf('<div id="uc-probability-tour">');
  const end = html.lastIndexOf("</script>");
  if (start < 0 || end < start) throw new Error(`No tour display in ${relative(repo, source)}`);
  const display = html.slice(start, end + "</script>".length);
  // This page has its own h1.
  if (!/<h1>[^<]*<\/h1>/.test(display)) throw new Error("The tour display has no title");
  return display.replace(/<h1>([^<]*)<\/h1>/, "<h2>$1</h2>");
}

function tourPage() {
  const init = readFileSync(join(theme, "theme-init.js"), "utf8").trim();
  const prose = renderMarkdown(join(repo, "site", "tour.md"));
  const slot = "<p>@TOUR@</p>";
  if (prose.split(slot).length !== 2) throw new Error("site/tour.md needs one paragraph @TOUR@");
  const body = prose.replace(slot, () => `<div class="uc-tour" id="display">\n${tourDisplay()}\n</div>`);
  const description = "An interactive tour of the data allowed by the instrumental variable, unrelated confounding " +
    "and full confounding models for three binary variables.";
  return `<!doctype html>
<html lang="en">
<head>
<meta charset="utf-8">
<meta name="viewport" content="width=device-width, initial-scale=1">
<script>${init}</script>
<title>A grand tour of three causal models</title>
<meta name="description" content="${escape(description)}">
<link rel="stylesheet" href="../assets/tokens.css">
<link rel="stylesheet" href="../assets/landing.css">
<link rel="stylesheet" href="../assets/tour.css">
<script src="../assets/theme.js" defer></script>
</head>
<body class="uc-tour-page">
<header class="uc-topbar">
  <a class="uc-brand" href="../">Unrelated confounding</a>
  <div class="uc-tools" id="uc-tools">
    <div class="uc-switcher" role="navigation" aria-label="Project sites"><a href="../">Overview</a><a href="../r/">R package</a><a href="../lean/">Lean book</a></div>
  </div>
</header>
<main class="uc-landing">
  <section class="uc-hero uc-hero-tour">
    <p class="uc-eyebrow">Interactive</p>
    <h1>A grand tour of three causal models</h1>
    <p class="uc-lead">What can the data look like if the causal graph is right? Turn the answer around and look at it from every side.</p>
  </section>
  <article class="uc-readme">
${body}
  </article>
</main>
<footer class="uc-footer">
  Source: <a href="${REPOSITORY}/tree/${BRANCH}/disseminate/probability-tour">${REPOSITORY.replace("https://", "")}</a>.
</footer>
<script>
document.addEventListener("DOMContentLoaded", function () {
  if (!window.UCTheme) return;
  var tools = document.getElementById("uc-tools");
  tools.replaceChildren(UCTheme.switcher(new URL("../", location.href), null), UCTheme.githubLink(), UCTheme.toggle());
});
// The "try" buttons drive the display through its own controls.
document.querySelectorAll(".uc-try").forEach(function (button) {
  button.addEventListener("click", function () {
    var view = JSON.parse(button.dataset.tour);
    var control = function (key) { return document.querySelector('#uc-probability-tour [data-control="' + key + '"]'); };
    [["focus", "change"], ["zoom", "input"], ["projection", "change"]].forEach(function (c) {
      var el = control(c[0]);
      el.value = view[c[0]];
      el.dispatchEvent(new Event(c[1]));
    });
    if (view.play) control("play").click();
    var calm = matchMedia("(prefers-reduced-motion: reduce)").matches;
    document.getElementById("display").scrollIntoView({ behavior: calm ? "auto" : "smooth", block: "start" });
  });
});
</script>
</body>
</html>
`;
}

// --------------------------------------------------------------------- assemble
function checkLinks(site) {
  const broken = [];
  for (const file of [join(site, "index.html"), join(site, "tour", "index.html")]) {
    const html = readFileSync(file, "utf8");
    const page = new URL(relative(site, file).split(sep).join("/"), "https://site.invalid/");
    for (const m of html.matchAll(/\b(?:href|src)="([^"#]*)[^"]*"/g)) {
      if (!m[1] || /^[a-z][a-z0-9+.-]*:/i.test(m[1])) continue;
      const target = new URL(m[1], page);
      let local = join(site, decodeURIComponent(target.pathname));
      if (existsSync(local) && statSync(local).isDirectory()) local = join(local, "index.html");
      if (!existsSync(local)) broken.push(`${relative(site, file)} → ${target.pathname}`);
    }
  }
  if (broken.length) throw new Error(`Broken local links:\n${broken.join("\n")}`);
}

if (resolve(out) !== join(repo, "_pages")) throw new Error("Refusing to clear an unexpected output path");
rmSync(out, { recursive: true, force: true });
mkdirSync(join(out, "assets"), { recursive: true });
for (const name of ["tokens.css", "theme.js", "landing.css", "tour.css"]) cpSync(join(theme, name), join(out, "assets", name));
cpSync(pkgdown, join(out, "r"), { recursive: true });
cpSync(lean, join(out, "lean"), { recursive: true });
writeFileSync(join(out, "index.html"), overviewPage(renderReadme()));
mkdirSync(join(out, "tour"));
writeFileSync(join(out, "tour", "index.html"), tourPage());
writeFileSync(join(out, ".nojekyll"), "");
checkLinks(out);
console.log(`Pages site ready in _pages/ (${files(out).length} files): overview, tour/, r/ (pkgdown), lean/ (Lean book).`);

// ---------------------------------------------------------------------- preview
const serveAt = process.argv.indexOf("--serve");
if (serveAt !== -1) {
  const port = Number(process.argv[serveAt + 1]) || 8100;
  const types = { ".html": "text/html; charset=utf-8", ".css": "text/css", ".js": "text/javascript", ".json": "application/json",
    ".svg": "image/svg+xml", ".png": "image/png", ".woff2": "font/woff2", ".txt": "text/plain; charset=utf-8", ".md": "text/plain; charset=utf-8" };
  createServer((req, res) => {
    let path = join(out, decodeURIComponent(new URL(req.url, "http://localhost").pathname));
    if (!path.startsWith(out)) { res.writeHead(403).end(); return; }
    if (existsSync(path) && statSync(path).isDirectory()) {
      if (!req.url.split("?")[0].endsWith("/")) { res.writeHead(301, { location: req.url.replace(/(\?|$)/, "/$1") }).end(); return; }
      path = join(path, "index.html");
    }
    if (!existsSync(path)) { res.writeHead(404).end("Not found"); return; }
    res.writeHead(200, { "content-type": types[extname(path)] || "application/octet-stream" });
    res.end(readFileSync(path));
  }).listen(port, "127.0.0.1", () => console.log(`Preview: http://127.0.0.1:${port}/`));
}

// Checks the assembled site: required pages exist, no local link or asset is missing,
// and no page is too large for a browser to load comfortably.
import { existsSync, readFileSync, statSync } from "node:fs";
import { dirname, join, relative, resolve, sep } from "node:path";
import { fileURLToPath } from "node:url";
import { files } from "./assemble-web.mjs";

const MAX_PAGE_BYTES = 15e6;

export function checkSite(site, { api = true } = {}) {
  site = resolve(site);
  const required = ["index.html", "guide/index.html", "scope/index.html", "resources/index.html",
    "UCConstraints/BinaryCuts/index.html", "UCConstraints/BinaryCubeATE/index.html"];
  if (api) required.push("docs/index.html", "docs/UCConstraints/BinaryCuts.html",
    "docs/declarations/declaration-data.bmp", "docs/search.js");
  for (const name of required) {
    if (!existsSync(join(site, name))) throw new Error(`Missing required page: ${name}`);
  }
  const htmlFiles = files(site).filter(x => x.endsWith(".html"));
  const broken = [];
  const large = [];
  const targets = new Map();
  for (const file of htmlFiles) {
    if (statSync(file).size > MAX_PAGE_BYTES) large.push(`${relative(site, file)} (${(statSync(file).size / 1e6).toFixed(1)} MB)`);
    const html = readFileSync(file, "utf8");
    const page = new URL(relative(site, file).split(sep).join("/"), "https://site.invalid/");
    const base = new URL(html.match(/<base\b[^>]*href="([^"]*)"/i)?.[1] || page.href, page);
    for (const match of html.matchAll(/\b(?:href|src)="([^"#]*)[^"]*"/g)) {
      const href = match[1].replaceAll("&amp;", "&");
      if (!href || /^(?:mailto:|javascript:|data:)/i.test(href)) continue;
      const target = new URL(href, base);
      if (target.origin !== page.origin) continue;
      if (!targets.has(target.pathname)) {
        let local = join(site, decodeURIComponent(target.pathname));
        if (existsSync(local) && statSync(local).isDirectory()) local = join(local, "index.html");
        targets.set(target.pathname, existsSync(local));
      }
      if (!targets.get(target.pathname)) broken.push(`${relative(site, file)} → ${target.pathname}`);
    }
  }
  if (broken.length) throw new Error(`Broken local links (${broken.length}):\n${[...new Set(broken)].slice(0, 30).join("\n")}`);
  if (large.length) throw new Error(`Pages larger than ${MAX_PAGE_BYTES / 1e6} MB:\n${large.join("\n")}`);
  const apiPages = htmlFiles.filter(p => relative(site, p).split(sep).join("/").startsWith("docs/UCConstraints"));
  if (api && apiPages.length < 7) throw new Error(`API output is incomplete: ${apiPages.length} project module pages`);
  console.log(`Website checks passed: ${htmlFiles.length} HTML pages, ${apiPages.length} project API pages, no missing local links or assets.`);
}

if (process.argv[1] && resolve(process.argv[1]) === fileURLToPath(import.meta.url)) {
  const site = resolve(process.argv[2] || join(dirname(dirname(fileURLToPath(import.meta.url))), "_site"));
  checkSite(site, { api: existsSync(join(site, "docs")) });
}

// Checks the assembled site: required pages exist, no local link or asset is missing,
// every goal state loaded on demand is present in its chunk, and no page is too large for a
// browser to load comfortably.
import { existsSync, readFileSync, statSync } from "node:fs";
import { dirname, join, relative, resolve, sep } from "node:path";
import { fileURLToPath } from "node:url";
import { decodeStateChunk, files } from "./assemble-web.mjs";

const MAX_PAGE_BYTES = 15e6;
// Browsers re-parent elements nested deeper than this (Chromium: 512), which breaks the page
// script; assemble-web.mjs flattens tactic nesting to stay well below it.
const MAX_ELEMENT_DEPTH = 400;
const VOID_TAGS = new Set(["area", "base", "br", "col", "embed", "hr", "img", "input", "link", "meta", "source", "track", "wbr"]);
function elementDepth(html) {
  const body = html.replace(/<script\b[\s\S]*?<\/script>|<style\b[\s\S]*?<\/style>|<!--[\s\S]*?-->/gi, "");
  let depth = 0, max = 0;
  for (const m of body.matchAll(/<(\/?)([a-zA-Z][a-zA-Z0-9-]*)\b[^>]*?(\/?)>/g)) {
    if (VOID_TAGS.has(m[2].toLowerCase()) || m[3]) continue;
    if (m[1]) depth--; else if (++depth > max) max = depth;
  }
  return max;
}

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
  const deep = [];
  const targets = new Map();
  const stateRefs = new Map();
  for (const file of htmlFiles) {
    if (statSync(file).size > MAX_PAGE_BYTES) large.push(`${relative(site, file)} (${(statSync(file).size / 1e6).toFixed(1)} MB)`);
    const html = readFileSync(file, "utf8");
    if (!relative(site, file).startsWith("docs" + sep)) {
      const depth = elementDepth(html);
      if (depth > MAX_ELEMENT_DEPTH) deep.push(`${relative(site, file)} (${depth} levels)`);
    }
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
    for (const match of html.matchAll(/\bdata-uc-state="([^"#]+)#(\d+)"/g)) {
      const chunk = new URL(match[1], base).pathname;
      if (!stateRefs.has(chunk)) stateRefs.set(chunk, []);
      stateRefs.get(chunk).push({ page: relative(site, file), index: Number(match[2]) });
    }
  }
  const missingStates = [];
  let stateCount = 0;
  for (const [chunk, refs] of stateRefs) {
    const local = join(site, decodeURIComponent(chunk));
    const entries = existsSync(local) ? decodeStateChunk(readFileSync(local)) : [];
    for (const ref of refs) {
      if (typeof entries[ref.index] !== "string") missingStates.push(`${ref.page} → ${chunk}#${ref.index}`);
      else stateCount++;
    }
  }
  if (missingStates.length) throw new Error(`Goal states missing from their chunks (${missingStates.length}):\n${missingStates.slice(0, 30).join("\n")}`);
  if (broken.length) throw new Error(`Broken local links (${broken.length}):\n${[...new Set(broken)].slice(0, 30).join("\n")}`);
  if (deep.length) throw new Error(`Pages nested deeper than ${MAX_ELEMENT_DEPTH} elements:\n${deep.join("\n")}`);
  if (large.length) throw new Error(`Pages larger than ${MAX_PAGE_BYTES / 1e6} MB:\n${large.join("\n")}`);
  const apiPages = htmlFiles.filter(p => relative(site, p).split(sep).join("/").startsWith("docs/UCConstraints"));
  if (api && apiPages.length < 7) throw new Error(`API output is incomplete: ${apiPages.length} project module pages`);
  console.log(`Website checks passed: ${htmlFiles.length} HTML pages, ${apiPages.length} project API pages, ` +
    `${stateCount} goal states loaded on demand, no missing local links, assets or goal states.`);
}

if (process.argv[1] && resolve(process.argv[1]) === fileURLToPath(import.meta.url)) {
  const site = resolve(process.argv[2] || join(dirname(dirname(fileURLToPath(import.meta.url))), "_site"));
  checkSite(site, { api: existsSync(join(site, "docs")) });
}

// Builds the website into _site/: checks the proofs, audits their logical dependencies,
// renders the Verso literate book and the doc-gen4 API reference, and assembles both.
//   node scripts/build-web.mjs            book and API reference
//   node scripts/build-web.mjs --no-api   book only (faster)
import { existsSync, lstatSync, mkdirSync, readFileSync, realpathSync, rmSync, writeFileSync } from "node:fs";
import { dirname, join } from "node:path";
import { fileURLToPath } from "node:url";
import { spawn } from "node:child_process";
import { assemble, files } from "./assemble-web.mjs";
import { checkSite } from "./check-web.mjs";

const root = dirname(dirname(fileURLToPath(import.meta.url)));
const withApi = !process.argv.includes("--no-api");
const env = { ...process.env, MATHLIB_NO_CACHE_ON_UPDATE: "1" };

async function lake(args, capture = false) {
  console.log(`\n> lake ${args.join(" ")}`);
  return new Promise((resolvePromise, reject) => {
    const child = spawn("lake", args, { cwd: root, env, stdio: capture ? ["ignore", "pipe", "inherit"] : "inherit" });
    let output = "";
    if (capture) child.stdout.on("data", chunk => { output += chunk; process.stdout.write(chunk); });
    child.on("error", reject);
    child.on("close", code => code === 0 ? resolvePromise(output.trim()) : reject(new Error(`lake exited ${code}`)));
  });
}

// 1. No unfinished proofs or added assumptions anywhere in the library.
for (const path of [join(root, "UCConstraints.lean"), ...files(join(root, "UCConstraints")).filter(p => p.endsWith(".lean"))]) {
  if (/\b(sorry|admit|axiom)\b/.test(readFileSync(path, "utf8"))) throw new Error(`Proof placeholder or axiom in ${path}`);
}

// 2. Build the library (and the API generator, if wanted) and audit the main theorems.
//    `-Kenv=dev` loads doc-gen4; all later commands use it so Lake does not reconfigure.
await lake(["-R", "-Kenv=dev", "build", "UCConstraints", "UCConstraints.Test.Smoke", ...(withApi ? ["@doc-gen4/doc-gen4"] : [])]);
const audit = await lake(["-Kenv=dev", "env", "lean", "UCConstraints/Test/Smoke.lean"], true);
const expected = readFileSync(join(root, "UCConstraints/Test/Smoke.lean"), "utf8").match(/^#print axioms /gm)?.length || 0;
const blocks = [...audit.matchAll(/depends on axioms:\s*\[([^\]]*)\]/g)];
const count = blocks.length + [...audit.matchAll(/does not depend on any axioms/g)].length;
const allowed = new Set(["propext", "Classical.choice", "Quot.sound"]);
for (const block of blocks) for (const entry of block[1].split(/\s*,\s*/).filter(Boolean)) {
  if (!allowed.has(entry.trim())) throw new Error(`Unexpected logical dependency: ${entry}`);
}
if (!expected || count !== expected) throw new Error(`Incomplete proof audit: ${count}/${expected}`);
console.log(`Proof audit passed: ${count} declarations, standard logical dependencies only.`);

// 3. The literate book.
const bookOutput = await lake(["-Kenv=dev", "query", ":literateHtml"], true);
const book = bookOutput.split(/\r?\n/).map(x => x.trim()).filter(x => existsSync(join(x, "index.html"))).at(-1);
if (!book) throw new Error("Verso did not return an HTML directory");

// 4. The API reference, for the project's own modules only.
let api = null;
if (withApi) {
  const apiBuild = join(root, ".lake/build/project-api");
  if (existsSync(apiBuild)) {
    if (lstatSync(apiBuild).isSymbolicLink() || !realpathSync(apiBuild).startsWith(realpathSync(root) + "/")) {
      throw new Error("API output must stay inside the project");
    }
    rmSync(apiBuild, { recursive: true });
  }
  mkdirSync(apiBuild, { recursive: true });
  await lake(["-Kenv=dev", "exe", "doc-gen4", "genCore", "--build", apiBuild, "UCConstraints", "api-docs.db"]);
  await lake(["-Kenv=dev", "exe", "doc-gen4", "fromDb", "--build", apiBuild, join(apiBuild, "api-docs.db")]);
  await lake(["-Kenv=dev", "exe", "doc-gen4", "headerData", "--build", apiBuild]);
  api = join(apiBuild, "doc");
}

// 5. Assemble and check.
const record = {
  toolchain: readFileSync(join(root, "lean-toolchain"), "utf8").trim(),
  auditedDeclarations: count,
  logicalDependencies: [...allowed],
  apiReference: withApi ? "UCConstraints modules (dependency APIs link to the Mathlib documentation)" : "not built",
  builtAt: new Date().toISOString(),
};
await assemble(book, api, record);
checkSite(join(root, "_site"), { api: withApi });
writeFileSync(join(root, ".lake/build/website-build.json"), JSON.stringify(record, null, 2) + "\n");
console.log("\nWebsite ready in _site/. Preview: node scripts/serve-web.mjs");

/**
 * Checks docs/rules.tex against docs/RULES.md: every rule of RULES.md is the
 * label of exactly one rule box `\begin{rul}{<anchor>}{<id>}{<title>}`, the
 * box shows the row's own id, no box has an anchor that RULES.md lacks, and
 * every `\ref` or `\hyperref` names a `\label` of the file, so that the PDF
 * shows no "??".
 *
 *   bun run test/rules-tex.ts
 */

import { readFileSync } from "node:fs";
import { join } from "node:path";

const ROOT = join(import.meta.dir, "..");

/** The anchor of a row id, as test/rules.ts makes it (that file runs its own check when imported). */
function anchorOf(id: string): string {
  return id
    .toLowerCase()
    .replace(/β/g, "beta")
    .replace(/η/g, "eta")
    .replace(/δ/g, "delta")
    .replace(/π/g, "pi")
    .replace(/ᴰ/g, "d")
    .replace(/\./g, "-")
    .replace(/[^a-z0-9-]/g, "");
}

const rules = readFileSync(join(ROOT, "docs/RULES.md"), "utf8");
const source = readFileSync(join(ROOT, "docs/rules.tex"), "utf8");
const tex = source
  .split("\n")
  .map((line) => line.replace(/(?<!\\)%.*$/, ""))
  .join("\n");
const problems: string[] = [];

/** RULES.md: anchor -> the id the row shows. A rule with no row in AnTT (names, scope, ...) shows its anchor. */
const expected = new Map<string, string>();
for (const m of rules.matchAll(/<a id="([^"]+)"><\/a>([^,|\n]*)/g)) {
  const anchor = m[1] ?? "";
  const id = (m[2] ?? "").trim();
  expected.set(anchor, anchorOf(id) === anchor ? id : anchor);
}

/** The id as rules.tex writes it, in the letters of RULES.md. */
function shown(display: string): string {
  return display
    .replace(/\^\{\\mathsf\s*\{?D\}?\}/g, "ᴰ")
    .replace(/\\beta\b/g, "β")
    .replace(/\\eta\b/g, "η")
    .replace(/\\Delta\b/g, "Δ")
    .replace(/\\Pi\b/g, "Π")
    .replace(/[${}\s]/g, "");
}

const boxes = new Map<string, number>();
for (const m of tex.matchAll(/\\begin\{rul\}\{([^}]*)\}\{((?:[^{}]|\{[^{}]*\})*)\}/g)) {
  const anchor = m[1] ?? "";
  boxes.set(anchor, (boxes.get(anchor) ?? 0) + 1);
  const want = expected.get(anchor);
  if (want === undefined) {
    problems.push(`rules.tex has a box #${anchor}, which RULES.md does not have`);
  } else if (shown(m[2] ?? "") !== want) {
    problems.push(`the box #${anchor} shows ${shown(m[2] ?? "")}, RULES.md says ${want}`);
  }
}
for (const [anchor, id] of expected) {
  const n = boxes.get(anchor) ?? 0;
  if (n === 0) problems.push(`${id} (#${anchor}) has no box in rules.tex`);
  if (n > 1) problems.push(`${id} (#${anchor}) has ${n} boxes in rules.tex`);
}

const labels = new Set([...tex.matchAll(/\\label\{([^}]+)\}/g)].map((m) => m[1] ?? ""));
for (const m of tex.matchAll(/\\(?:ref|pageref|autoref|hyperref)(?:\{|\[)([^}\]]+)[}\]]/g)) {
  const target = m[1] ?? "";
  if (target.includes("#")) continue; // a macro parameter, as in \hyperref[diff:#1]
  if (!labels.has(target)) problems.push(`\\ref to ${target}, which no \\label defines`);
}
for (const m of source.matchAll(/%%[A-Z-]+%%/g)) problems.push(`placeholder ${m[0]} is still there`);

console.log(`${expected.size} rules in RULES.md, ${boxes.size} boxes in rules.tex`);
for (const p of problems) console.log(`  ${p}`);
process.exit(problems.length === 0 ? 0 : 1);

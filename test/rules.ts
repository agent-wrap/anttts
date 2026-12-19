/**
 * Checks docs/RULES.md: its anchors are unique, every row id of AnTT's
 * judge-rules.md has one, and every TypeScript function the file cites
 * exists in src/kernel/.
 *
 *   bun run test/rules.ts
 *
 * judge-rules.md is read at ANTT_JUDGE_RULES, else in the AnTT checkout at
 * ANTT_REPO, default ../rattle/antt beside this repository.
 */

import { existsSync, readFileSync } from "node:fs";
import { join, resolve } from "node:path";

const ROOT = join(import.meta.dir, "..");
const ANTT_REPO = resolve(process.env["ANTT_REPO"] ?? join(import.meta.dir, "..", "..", "rattle", "antt"));
const JUDGE_RULES = process.env["ANTT_JUDGE_RULES"] ?? join(ANTT_REPO, "docs", "kernel", "judge-rules.md");

/** The anchor of a row id: lower case, Greek letters spelled out, `.` as `-`. */
export function anchorOf(id: string): string {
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
const problems: string[] = [];

const anchors = [...rules.matchAll(/<a id="([^"]+)"><\/a>/g)].map((m) => m[1] ?? "");
const seen = new Set<string>();
for (const a of anchors) {
  if (seen.has(a)) problems.push(`anchor #${a} appears twice`);
  seen.add(a);
}

let ids = 0;
if (existsSync(JUDGE_RULES)) {
  for (const line of readFileSync(JUDGE_RULES, "utf8").split("\n")) {
    const m = /^\| (.+?) \| .+ \|$/.exec(line);
    if (m === null || m[1] === "id" || (m[1] ?? "").startsWith("---")) continue;
    for (const id of (m[1] ?? "").split(/,\s*/)) {
      ids += 1;
      if (!seen.has(anchorOf(id.trim()))) problems.push(`the row id ${id} has no anchor #${anchorOf(id.trim())}`);
    }
  }
} else {
  console.log(`(${JUDGE_RULES} is not here: the row ids were not compared)`);
}

const sources = new Map<string, string>();
const source = (file: string): string | undefined => {
  if (!sources.has(file)) {
    const p = join(ROOT, "src/kernel", file);
    sources.set(file, existsSync(p) ? readFileSync(p, "utf8") : "");
  }
  return sources.get(file) || undefined;
};
let cited = 0;
for (const line of rules.split("\n")) {
  const cells = line.split(/(?<!\\)\|/);
  // the TypeScript column: the third cell of a row table, the last of the table of extra rules
  const ts = cells.length === 6 ? cells[3] : cells.length === 4 ? cells[2] : undefined;
  if (ts === undefined) continue;
  let file: string | null = null;
  for (const m of ts.matchAll(/([a-z]+\.ts)|`([^`]+)`/g)) {
    if (m[1] !== undefined) {
      file = m[1];
      if (source(file) === undefined) problems.push(`${file} is not in src/kernel/`);
      continue;
    }
    const name = m[2] ?? "";
    if (file === null || !/^[A-Za-z_][A-Za-z0-9_]*$/.test(name)) continue;
    cited += 1;
    const text = source(file) ?? "";
    const defined = new RegExp(`\\b(function|const|class|interface|type|let)\\s+${name}\\b|^\\s*(?:(?:private|static|readonly|export)\\s+)*${name}\\??\\s*[(<:=]`, "m");
    if (!defined.test(text)) problems.push(`${file} defines no \`${name}\``);
  }
}

console.log(`${anchors.length} anchors, ${ids} row ids compared, ${cited} TypeScript names cited`);
for (const p of problems) console.log(`  ${p}`);
process.exit(problems.length === 0 ? 0 : 1);

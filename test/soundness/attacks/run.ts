/**
 * The attack runner: loads every `*.core.antt` under test/soundness/attacks/text
 * through the reader and the kernel, and compares each verdict with the
 * file's header, as test/gate.ts does for AnTT's fixtures.
 *
 *   bun run test/soundness/attacks/run.ts [--only=<path part>] [--quiet] [--show]
 *
 * Line 1 is `-- expect: accept` or `-- expect: reject [Kind] <definition>`.
 * A refusal passes only STRICTLY: the kind and the definition must match.
 * Every attack `X.core.antt` has an honest twin: `XTwin.core.antt` beside it,
 * or the file named by a `-- twin: <file>` line. A `-- skip: <reason>` line
 * in the first ten lines makes the file count as skipped (an open fault).
 * The exit code is 1 when any file does not match or a twin is missing.
 */

import { existsSync, readdirSync, readFileSync, statSync } from "node:fs";
import { basename, dirname, join, relative } from "node:path";
import { Kernel } from "../../../src/kernel/kernel.ts";
import { Session } from "../../../src/text/session.ts";

const ROOT = join(import.meta.dir, "text");
const args = process.argv.slice(2);
const only = args.find((a) => a.startsWith("--only="))?.slice(7);
const quiet = args.includes("--quiet");
const show = args.includes("--show");

type Expect = { accept: true } | { accept: false; kind: string; name: string };

function header(src: string): { expect: Expect; twin: string | null; skip: string | null } | null {
  const lines = src.split("\n").slice(0, 10).map((l) => l.trim());
  const first = lines[0] ?? "";
  const twin = lines.find((l) => l.startsWith("-- twin:"))?.slice(8).trim() ?? null;
  const skip = lines.find((l) => l.startsWith("-- skip:"))?.slice(8).trim() ?? null;
  if (first === "-- expect: accept") return { expect: { accept: true }, twin, skip };
  const m = /^-- expect: reject \[([^\]]+)\] (\S+)$/.exec(first);
  if (m === null) return null;
  return { expect: { accept: false, kind: m[1]!, name: m[2]! }, twin, skip };
}

function files(dir: string): string[] {
  const out: string[] = [];
  for (const name of readdirSync(dir).sort()) {
    const p = join(dir, name);
    if (statSync(p).isDirectory()) out.push(...files(p));
    else if (name.endsWith(".core.antt")) out.push(p);
  }
  return out;
}

const crash = (e: unknown): string => (e instanceof Error ? `${e.name}: ${e.message}` : String(e));

let attacks = 0;
let attacksPass = 0;
let twins = 0;
let twinsPass = 0;
let skipped = 0;
const failures: string[] = [];
const started = performance.now();

for (const path of files(ROOT)) {
  const rel = relative(ROOT, path);
  if (only !== undefined && !rel.includes(only)) continue;
  const src = readFileSync(path, "utf8");
  const h = header(src);
  if (h === null) {
    failures.push(`${rel}: bad header`);
    continue;
  }
  if (!h.expect.accept) {
    const twin = h.twin ?? basename(path).replace(/\.core\.antt$/, "Twin.core.antt");
    if (!existsSync(join(dirname(path), twin))) failures.push(`${rel}: no honest twin ${twin}`);
  }
  if (h.skip !== null) {
    skipped += 1;
    if (!quiet) console.log(`skip  ${rel}: ${h.skip}`);
    continue;
  }
  let error;
  let admitted = 0;
  try {
    const out = new Session(new Kernel()).load(src);
    error = out.error;
    admitted = out.admitted.length;
  } catch (e) {
    error = { kind: "Crash", message: crash(e), definition: null, line: 0, col: 0 };
  }
  const got = error === null ? "accepted" : `[${error.kind}] in ${error.definition ?? "-"} at ${error.line}:${error.col}: ${error.message.split("\n")[0]}`;
  if (h.expect.accept) {
    twins += 1;
    if (error === null && admitted > 0) twinsPass += 1;
    else failures.push(`${rel}: expected accept, got ${got}`);
    continue;
  }
  attacks += 1;
  if (show) console.log(`${rel}: ${got}`);
  if (error !== null && error.kind === h.expect.kind && error.definition === h.expect.name) attacksPass += 1;
  else failures.push(`${rel}: expected [${h.expect.kind}] in ${h.expect.name}, got ${got}`);
}

console.log(`attacks refused ${attacksPass}/${attacks}, twins accepted ${twinsPass}/${twins}, skipped ${skipped}, time ${((performance.now() - started) / 1000).toFixed(1)} s`);
console.log(`${failures.length} mismatches`);
for (const f of failures) console.log(`  ${f}`);
process.exit(failures.length === 0 ? 0 : 1);

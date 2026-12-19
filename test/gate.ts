/**
 * The fixture gate: runs the reference fixtures through the reader and the
 * kernel and compares each verdict with the fixture's header.
 *
 *   bun run test/gate.ts [--stage=<n>] [--all] [--area=<name>] [--show=<n>] [--only=<path part>]
 *
 * Line 1 of a fixture is `-- expect: accept` or
 * `-- expect: reject [Kind] <definition>`. A rejection passes STRICTLY when
 * the kind matches and the error is in the named definition, LOOSELY when the
 * kind alone matches. An accepted text must admit at least one item.
 * Line 2 may be `-- nf: <definition>`: then the definition's normal form,
 * printed, must equal the sidecar `X.core.nf` beside `X.core.antt` (up to
 * trailing white space). A sidecar with no such line is a failure too.
 *
 * Only the fixtures of stage `--stage` (default 1) and below run; `--all`
 * runs every fixture. A fixture's stage is that of the forms it writes.
 * This file does the I/O; the reader and the kernel do none.
 *
 * The fixtures are read at ANTT_FIXTURES, else in the AnTT checkout at
 * ANTT_REPO, default ../rattle/antt beside this repository.
 */

import { existsSync, readdirSync, readFileSync, statSync } from "node:fs";
import { join, relative, resolve } from "node:path";
import { Kernel } from "../src/kernel/kernel.ts";
import { blocks, lex, type Tok } from "../src/text/lexer.ts";
import { normalForm } from "../src/text/normal.ts";
import { Session } from "../src/text/session.ts";

const ANTT_REPO = resolve(process.env["ANTT_REPO"] ?? join(import.meta.dir, "..", "..", "rattle", "antt"));
const ROOT = process.env["ANTT_FIXTURES"] ?? join(ANTT_REPO, "fixtures");
const args = process.argv.slice(2);
const flag = (name: string): string | undefined => args.find((a) => a.startsWith(`--${name}=`))?.slice(name.length + 3);
const all = args.includes("--all");
const maxStage = all ? Infinity : Number(flag("stage") ?? "1");
const byStage = new Map<number, number>();
const areaFilter = flag("area");
const only = flag("only");
const show = Number(flag("show") ?? "40");

if (!existsSync(join(ROOT, "accept")) || !existsSync(join(ROOT, "reject"))) {
  console.error(`no fixtures at ${ROOT}: set ANTT_FIXTURES to AnTT's fixtures folder, or ANTT_REPO to its checkout`);
  process.exit(2);
}

/** An exception's message and the top of its stack, on one line. */
const crashText = (e: unknown): string =>
  e instanceof Error ? [e.message, ...(e.stack ?? "").split("\n").filter((l) => l.trim().startsWith("at ")).slice(0, 3).map((l) => l.trim().replace(/\(.*\/src\//, "("))].join(" | ") : String(e);

type Expect = { accept: true } | { accept: false; kind: string; name: string | null };

function header(src: string): { expect: Expect; nf: string | null } | null {
  const [first = "", second = ""] = src.split("\n");
  const line = first.trim();
  const nf = second.trim().startsWith("-- nf:") ? second.trim().slice(6).trim() : null;
  if (line === "-- expect: accept") return { expect: { accept: true }, nf };
  const m = /^-- expect: reject \[([^\]]*)\](.*)$/.exec(line);
  if (m === null) return null;
  const name = (m[2] ?? "").trim();
  return { expect: { accept: false, kind: (m[1] ?? "").trim(), name: name === "" ? null : name }, nf };
}

/** The stage that first supports each word. Words not listed are stage 1. */
const STAGE_OF_WORD = new Map<string, number>([
  ...["𝕀", "𝔽", "Υ", "Ext", "PathP", "Path", "in_s", "out_s", "Sub", "sealed", "symbol"].map((w) => [w, 2] as const),
  ...["[", "]", "↦", "*", "⊤", "⊥", "∧", "∨", "⟨", "⟩", "@"].map((w) => [w, 2] as const),
  ...["coe", "fcoe", "tcoe", "hcom"].map((w) => [w, 4] as const),
  ...["V", "vin", "vproj", "box", "cap"].map((w) => [w, 5] as const),
]);
const STAGE_OF_NAME = new Map([["Fiber", 5], ["IsContr", 5], ["Equiv", 5], ["Prim", 5]]);
/** Native literals (\`\\nat 5\`) are outside the plan: no stage supports them. */
const NEVER = 9;

function stageOfTok(tok: Tok): number {
  if (tok.t === "Lit") return NEVER;
  if (tok.t === "Ident" || tok.t === "Proj" || tok.t === "Marked") return STAGE_OF_NAME.get(tok.name) ?? 1;
  return STAGE_OF_WORD.get(tok.t) ?? 1;
}

/**
 * The stage a text needs: the largest stage of its tokens, and at least 3
 * when a data declaration mentions 𝕀 (a higher inductive type).
 */
function stageOf(src: string): number {
  try {
    let stage = 1;
    for (const b of blocks(src)) {
      const toks = lex(src, b.start, b.end).map(([tok]) => tok);
      for (const tok of toks) stage = Math.max(stage, stageOfTok(tok));
      const first = toks[0];
      const isData = first?.t === "Reserved" && first.word === "data";
      if (isData && toks.some((t) => t.t === "𝕀")) stage = Math.max(stage, 3);
    }
    return stage;
  } catch {
    // A text the lexer refuses is refused at any stage, as Parse.
    return 1;
  }
}

function walk(dir: string): string[] {
  const out: string[] = [];
  for (const name of readdirSync(dir).sort()) {
    const p = join(dir, name);
    if (statSync(p).isDirectory()) out.push(...walk(p));
    else if (name.endsWith(".core.antt")) out.push(p);
  }
  return out;
}

interface Row {
  accept: number;
  acceptPass: number;
  reject: number;
  strict: number;
  loose: number;
  nf: number;
  nfPass: number;
  skipped: number;
}
const rows = new Map<string, Row>();
const row = (area: string): Row => {
  let r = rows.get(area);
  if (r === undefined) {
    r = { accept: 0, acceptPass: 0, reject: 0, strict: 0, loose: 0, nf: 0, nfPass: 0, skipped: 0 };
    rows.set(area, r);
  }
  return r;
};
const failures: string[] = [];
const kindsSeen = new Map<string, number>();
const started = performance.now();
let slowest = { file: "", ms: 0 };

for (const under of ["accept", "reject"] as const) {
  for (const path of walk(join(ROOT, under))) {
    const rel = relative(ROOT, path);
    const area = rel.split("/")[1] ?? "?";
    if (areaFilter !== undefined && area !== areaFilter) continue;
    if (only !== undefined && !rel.includes(only)) continue;
    const src = readFileSync(path, "utf8");
    const h = header(src);
    const r = row(area);
    if (h === null) {
      failures.push(`${rel}: bad header`);
      continue;
    }
    const stage = stageOf(src);
    byStage.set(stage, (byStage.get(stage) ?? 0) + 1);
    if (stage > maxStage) {
      r.skipped += 1;
      continue;
    }
    const t0 = performance.now();
    let outcome;
    const kernel = new Kernel();
    try {
      outcome = new Session(kernel).load(src);
    } catch (e) {
      outcome = { admitted: [], error: { kind: "Crash", message: crashText(e), definition: null, line: 0, col: 0 } };
    }
    const ms = performance.now() - t0;
    if (ms > slowest.ms) slowest = { file: rel, ms };
    const e = outcome.error;
    const got = e === null ? "accepted" : `[${e.kind}] in ${e.definition ?? "-"} at ${e.line}:${e.col}: ${e.kind === "Crash" ? e.message : e.message.split("\n")[0]}`;
    if (h.expect.accept) {
      r.accept += 1;
      if (e === null && outcome.admitted.length > 0) r.acceptPass += 1;
      else failures.push(`${rel}: expected accept, got ${e === null ? "nothing admitted" : got}`);
      const sidecar = path.replace(/\.core\.antt$/, ".core.nf");
      if (h.nf === null) {
        if (existsSync(sidecar)) failures.push(`${rel}: a .core.nf sidecar, but no \`-- nf:\` line`);
        continue;
      }
      r.nf += 1;
      if (!existsSync(sidecar)) {
        failures.push(`${rel}: \`-- nf: ${h.nf}\` but no sidecar`);
        continue;
      }
      const want = readFileSync(sidecar, "utf8").trimEnd();
      let nf: ReturnType<typeof normalForm> | null = null;
      try {
        nf = e === null ? normalForm(kernel, h.nf) : null;
      } catch (x) {
        nf = { ok: false, kind: "Crash", message: crashText(x) };
      }
      if (nf?.ok === true && nf.text.trimEnd() === want) r.nfPass += 1;
      else failures.push(`${rel}: normal form of ${h.nf}\n      want ${want}\n      got  ${nf === null ? "(not loaded)" : nf.ok ? nf.text : `[${nf.kind}] ${nf.message}`}`);
      continue;
    }
    r.reject += 1;
    const want = h.expect;
    if (e !== null && e.kind === want.kind) {
      r.loose += 1;
      if (want.name === null || e.definition === want.name) {
        r.strict += 1;
        continue;
      }
    }
    if (e !== null) kindsSeen.set(`${want.kind} <- ${e.kind}`, (kindsSeen.get(`${want.kind} <- ${e.kind}`) ?? 0) + 1);
    failures.push(`${rel}: expected [${want.kind}] in ${want.name ?? "-"}, got ${got}`);
  }
}

const total: Row = { accept: 0, acceptPass: 0, reject: 0, strict: 0, loose: 0, nf: 0, nfPass: 0, skipped: 0 };
console.log("area                 accept      reject strict   reject loose      nf   skipped");
for (const [area, r] of [...rows].sort()) {
  for (const k of Object.keys(total) as (keyof Row)[]) total[k] += r[k];
  console.log(
    `${area.padEnd(20)} ${`${r.acceptPass}/${r.accept}`.padStart(9)} ${`${r.strict}/${r.reject}`.padStart(14)} ${`${r.loose}/${r.reject}`.padStart(14)} ${`${r.nfPass}/${r.nf}`.padStart(7)} ${String(r.skipped).padStart(9)}`,
  );
}
const t = total;
console.log(
  `${"total".padEnd(20)} ${`${t.acceptPass}/${t.accept}`.padStart(9)} ${`${t.strict}/${t.reject}`.padStart(14)} ${`${t.loose}/${t.reject}`.padStart(14)} ${`${t.nfPass}/${t.nf}`.padStart(7)} ${String(t.skipped).padStart(9)}`,
);
console.log(`fixtures by stage: ${[...byStage].sort((a, b) => a[0] - b[0]).map(([k, n]) => `${k}: ${n}`).join(", ")}`);
console.log(`time ${((performance.now() - started) / 1000).toFixed(1)} s; slowest ${slowest.file} ${slowest.ms.toFixed(0)} ms`);
if (kindsSeen.size > 0) {
  console.log("\nwrong kinds (expected <- got):");
  for (const [k, n] of [...kindsSeen].sort((a, b) => b[1] - a[1])) console.log(`  ${String(n).padStart(4)}  ${k}`);
}
console.log(`\n${failures.length} mismatches${failures.length > show ? ` (first ${show})` : ""}:`);
for (const f of failures.slice(0, show)) console.log(`  ${f}`);
process.exit(failures.length === 0 ? 0 : 1);

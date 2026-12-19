/**
 * Term conformance: the kernel's terms are AnTT's terms, judged by AnTT's
 * own digests (docs/export-format.md §3).
 *
 *   bun run test/terms.ts [--std=FILE] [--fixtures] [--grammar]
 *
 * 1. `stdRoundTrip`: every message of an export, its roots turned into the
 *    kernel's terms (src/export/convert.ts) and encoded back, hashes to
 *    AnTT's digest.
 * 2. `fixtureDigests`: AnTT's fixtures are exported by `antt-export`; the
 *    terms that this repository's reader (src/text) makes of the same text
 *    hash to the same digests. A reject fixture is cut before the item
 *    where our reader refuses it.
 * 3. `grammarCheck` (test/grammar.ts): AnTT's term grammar against
 *    src/kernel/term.ts, node by node; the wire tags; the places' classes.
 *
 * The checkout is found at ANTT_REPO (default ../rattle/antt beside this
 * repository); the binary at ANTT_EXPORT_BIN (default
 * target/release/antt-export in the checkout). Exports are cached by the
 * text's hash in ANTT_EXPORT_CACHE (default a directory in the system's
 * temporary directory).
 */

import { createHash } from "node:crypto";
import { existsSync, mkdirSync, readdirSync, readFileSync, statSync, writeFileSync } from "node:fs";
import { tmpdir } from "node:os";
import { join, relative, resolve } from "node:path";
import { Kernel, type AxiomDecl, type DataDecl, type DefinitionDecl, type RecordDecl, type SealedDecl, type SymbolDecl, type Verdict } from "../src/kernel/kernel.ts";
import { ToTerm, termToRaw } from "../src/export/convert.ts";
import { axiomMessages, dataMessage, definitionMessages, recordMessage, sealedMessages, symbolMessages } from "../src/export/encode.ts";
import { KERNEL_PRELUDE, messageDigest, readExport, type ExportItem, type Message } from "../src/export/file.ts";
import { Interner } from "../src/export/stream.ts";
import { Session } from "../src/text/session.ts";
import { grammarCheck } from "./grammar.ts";

export const ANTT_REPO = resolve(process.env["ANTT_REPO"] ?? join(import.meta.dir, "..", "..", "rattle", "antt"));
export const ANTT_EXPORT_BIN = process.env["ANTT_EXPORT_BIN"] ?? join(ANTT_REPO, "target", "release", "antt-export");
const CACHE = process.env["ANTT_EXPORT_CACHE"] ?? join(tmpdir(), "anttts-fixture-exports");

export interface StdReport {
  items: number;
  messages: number;
  /** Of which data declarations' messages, with their eliminator types and computation rules. */
  dataMessages: number;
  roots: number;
  mismatches: string[];
}

/** Check 1: each message, its roots sent through the kernel's terms and back, hashes to AnTT's digest. */
export function stdRoundTrip(bytes: Uint8Array): StdReport {
  const file = readExport(bytes);
  const tt = new ToTerm();
  const interner = new Interner();
  const report: StdReport = { items: file.items.length, messages: 0, dataMessages: 0, roots: 0, mismatches: [] };
  for (const item of file.items) {
    item.messages.forEach((m, k) => {
      report.messages++;
      if (m.kind === "data") report.dataMessages++;
      const digest = messageDigest(m, (n) => {
        report.roots++;
        return termToRaw(tt.term(n));
      }, interner);
      if (digest !== item.digests[k]) report.mismatches.push(`${item.name}: message ${k} (${m.kind})`);
    });
  }
  return report;
}

type Recorded =
  | { kind: "def"; d: DefinitionDecl }
  | { kind: "axiom"; d: AxiomDecl }
  | { kind: "sealed"; d: SealedDecl }
  | { kind: "symbol"; d: SymbolDecl }
  | { kind: "record"; d: RecordDecl }
  | { kind: "data"; d: DataDecl };

/** A kernel that keeps every declaration it admits, as the reader handed it over. */
class Recorder extends Kernel {
  readonly items: { name: string; item: Recorded }[] = [];

  private keep(v: Verdict, name: string, item: Recorded): Verdict {
    if (v.ok) this.items.push({ name, item });
    return v;
  }

  override addDefinition(d: DefinitionDecl): Verdict {
    return this.keep(super.addDefinition(d), d.name, { kind: "def", d });
  }
  override addAxiom(d: AxiomDecl): Verdict {
    return this.keep(super.addAxiom(d), d.name, { kind: "axiom", d });
  }
  override addSealed(d: SealedDecl): Verdict {
    return this.keep(super.addSealed(d), d.name, { kind: "sealed", d });
  }
  override addSymbol(d: SymbolDecl): Verdict {
    return this.keep(super.addSymbol(d), d.name, { kind: "symbol", d });
  }
  override addRecord(d: RecordDecl): Verdict {
    return this.keep(super.addRecord(d), d.name, { kind: "record", d });
  }
  override addData(d: DataDecl): Verdict {
    return this.keep(super.addData(d), d.sorts[0]?.name ?? "?", { kind: "data", d });
  }
}

/** Our messages for an item, beside AnTT's (whose derived roots a data declaration takes). */
function ourMessages(r: Recorded, theirs: ExportItem): Message[] | string {
  switch (r.kind) {
    case "def":
      return definitionMessages(r.d);
    case "axiom":
      return axiomMessages(r.d);
    case "sealed":
      return sealedMessages(r.d);
    case "symbol":
      return symbolMessages(r.d);
    case "record":
      return [recordMessage(r.d)];
    case "data": {
      const m = theirs.messages[0];
      if (m?.kind !== "data") return `AnTT's item is a ${m?.kind}, ours a data declaration`;
      if (m.sorts.length !== r.d.sorts.length || m.cons.length !== r.d.cons.length) return "the numbers of sorts or constructors differ";
      const ours = dataMessage(r.d, {
        elim: (k) => m.sorts[k]!.elim,
        iota: (k) => ({ lhs: m.cons[k]!.iotaLhs, rhs: m.cons[k]!.iotaRhs }),
      });
      return ours === null ? "a face that is no equation of §3" : [ours];
    }
  }
}

/** Which root of two messages differs, for a report. */
function whereDiffers(ours: Message, theirs: Message, interner: Interner): string {
  const roots = (m: Message): [string, ReturnType<typeof termToRaw>][] => {
    switch (m.kind) {
      case "def iface":
        return [["type", m.type]];
      case "def body":
        return [["body", m.body]];
      case "symbol iface":
        return [["bound", m.bound]];
      case "record":
        return [["formation", m.formation], ...m.params.map((p): [string, typeof p.type] => [`param ${p.name}`, p.type]), ...m.fields.map((f): [string, typeof f.type] => [`field ${f.name}`, f.type])];
      case "data":
        return [
          ...m.sorts.map((s): [string, typeof s.formation] => [`formation of ${s.name}`, s.formation]),
          ...m.cons.flatMap((c): [string, typeof c.ctorTy][] => [[`type of ${c.name}`, c.ctorTy], [`term of ${c.name}`, c.ctorTm], ...c.faces.map((f, k): [string, typeof f.term] => [`face ${k} of ${c.name}`, f.term])]),
        ];
      default:
        return [];
    }
  };
  if (ours.kind !== theirs.kind) return `kinds ${ours.kind} and ${theirs.kind}`;
  const a = roots(ours);
  const b = roots(theirs);
  if (a.length !== b.length) return `${a.length} and ${b.length} roots`;
  const k = a.findIndex(([, n], i) => !interner.same(n, b[i]![1]));
  return k < 0 ? "no root differs: a name, a count, a level or a face's equation" : `the ${a[k]![0]}`;
}

function fixtures(dir: string): string[] {
  const out: string[] = [];
  for (const name of readdirSync(dir).sort()) {
    const p = join(dir, name);
    if (statSync(p).isDirectory()) out.push(...fixtures(p));
    else if (name.endsWith(".core.antt")) out.push(p);
  }
  return out;
}

/**
 * The 1-based line where the declaration holding `line` starts: a
 * declaration starts at the beginning of a line, and a definition's clause
 * `f = …` belongs with its signature `f : …` before it.
 */
function declarationStart(src: string, line: number): number {
  const lines = src.split("\n");
  const starts = (i: number): boolean => /^[^\s-]|^-[^-]/.test(lines[i] ?? "");
  let i = Math.min(line, lines.length) - 1;
  while (i > 0 && !starts(i)) i--;
  const head = /^(\S+?)(?:\.\{[^}]*\})?\s*=/.exec(lines[i]!);
  if (head !== null) {
    let j = i - 1;
    while (j > 0 && !starts(j)) j--;
    if (j >= 0 && starts(j) && new RegExp(`^${head[1]!.replace(/[.*+?^${}()|[\]\\]/g, "\\$&")}(?:\\.\\{[^}]*\\})?\\s*:`).test(lines[j]!)) i = j;
  }
  return i + 1;
}

/** AnTT's export of a text, by its hash: the bytes, or AnTT's refusal. */
function exportOf(text: string): { bytes: Uint8Array } | { refused: string } {
  mkdirSync(CACHE, { recursive: true });
  const key = createHash("sha256").update(text).digest("hex").slice(0, 32);
  const out = join(CACHE, `${key}.export`);
  const no = join(CACHE, `${key}.refused`);
  if (existsSync(out)) return { bytes: new Uint8Array(readFileSync(out)) };
  if (existsSync(no)) return { refused: readFileSync(no, "utf8") };
  const src = join(CACHE, `${key}.core.antt`);
  writeFileSync(src, text);
  const run = Bun.spawnSync([ANTT_EXPORT_BIN, "-o", out, src], { stdout: "pipe", stderr: "pipe" });
  if (run.exitCode === 0 && existsSync(out)) return { bytes: new Uint8Array(readFileSync(out)) };
  const why = `exit ${run.exitCode}: ${run.stderr.toString().trim().split("\n")[0] ?? ""}`;
  if (run.exitCode === 1) writeFileSync(no, why);
  return { refused: why };
}

export interface FixtureReport {
  /** Texts given to antt-export: accept fixtures whole, reject fixtures cut before the refused item. */
  exported: { accept: number; reject: number };
  /** Items compared, past AnTT's built-ins, and messages found equal by digest. */
  items: number;
  messages: number;
  equal: number;
  /** Reject fixtures with nothing to compare, by reason. */
  skipped: Record<string, number>;
  mismatches: string[];
}

/** Check 2: our reader's terms against AnTT's, by AnTT's digests, over every fixture. */
export function fixtureDigests(root = join(ANTT_REPO, "fixtures")): FixtureReport {
  const report: FixtureReport = { exported: { accept: 0, reject: 0 }, items: 0, messages: 0, equal: 0, skipped: {}, mismatches: [] };
  const skip = (why: string): void => {
    report.skipped[why] = (report.skipped[why] ?? 0) + 1;
  };
  const interner = new Interner();
  for (const under of ["accept", "reject"] as const) {
    for (const path of fixtures(join(root, under))) {
      const rel = relative(root, path);
      const src = readFileSync(path, "utf8");
      const kernel = new Recorder();
      const outcome = new Session(kernel).load(src);
      let text = src;
      if (under === "accept") {
        if (outcome.error !== null) {
          report.mismatches.push(`${rel}: our reader refuses an accept fixture: ${outcome.error.kind}`);
          continue;
        }
      } else {
        if (outcome.error === null) {
          report.mismatches.push(`${rel}: our reader accepts a reject fixture`);
          continue;
        }
        if (kernel.items.length === 0) {
          skip("nothing is admitted before the refused item");
          continue;
        }
        text = src.split("\n").slice(0, declarationStart(src, outcome.error.line) - 1).join("\n") + "\n";
      }
      const exp = exportOf(text);
      if ("refused" in exp) {
        if (under === "accept") report.mismatches.push(`${rel}: antt-export refuses it: ${exp.refused}`);
        else skip("AnTT refuses the text before the item our reader refuses");
        continue;
      }
      report.exported[under]++;
      const theirs = readExport(exp.bytes).items.slice(KERNEL_PRELUDE.length);
      const names = (xs: readonly { name: string }[]): string => xs.map((x) => x.name).join(", ");
      if (names(theirs) !== names(kernel.items)) {
        report.mismatches.push(`${rel}: the items differ: AnTT [${names(theirs)}], ours [${names(kernel.items)}]`);
        continue;
      }
      theirs.forEach((item, k) => {
        report.items++;
        const ours = ourMessages(kernel.items[k]!.item, item);
        if (typeof ours === "string") {
          report.mismatches.push(`${rel}: ${item.name}: ${ours}`);
          return;
        }
        if (ours.length !== item.messages.length) {
          report.mismatches.push(`${rel}: ${item.name}: ${ours.length} messages, AnTT ${item.messages.length}`);
          return;
        }
        ours.forEach((m, j) => {
          report.messages++;
          if (messageDigest(m, undefined, interner) === item.digests[j]) report.equal++;
          else report.mismatches.push(`${rel}: ${item.name}: message ${j} differs: ${whereDiffers(m, item.messages[j]!, interner)}`);
        });
      });
    }
  }
  return report;
}

if (import.meta.main) {
  const args = process.argv.slice(2);
  const std = args.find((a) => a.startsWith("--std="))?.slice(6);
  let failed = false;
  if (std !== undefined) {
    const t0 = performance.now();
    const r = stdRoundTrip(new Uint8Array(readFileSync(std)));
    console.log(`std round trip: ${r.items} items, ${r.messages} messages (${r.dataMessages} of data declarations), ${r.roots} roots; ${r.messages - r.mismatches.length} digests equal (${((performance.now() - t0) / 1000).toFixed(1)} s)`);
    for (const m of r.mismatches.slice(0, 20)) console.log(`  ${m}`);
    failed ||= r.mismatches.length > 0;
  }
  if (args.includes("--fixtures")) {
    const t0 = performance.now();
    const r = fixtureDigests();
    console.log(`fixtures: exported ${r.exported.accept} accept and ${r.exported.reject} reject prefixes; ${r.items} items, ${r.equal}/${r.messages} messages equal by digest (${((performance.now() - t0) / 1000).toFixed(1)} s)`);
    for (const [why, n] of Object.entries(r.skipped)) console.log(`  skipped ${n}: ${why}`);
    for (const m of r.mismatches.slice(0, 40)) console.log(`  ${m}`);
    if (r.mismatches.length > 40) console.log(`  … ${r.mismatches.length - 40} more`);
    failed ||= r.mismatches.length > 0;
  }
  if (args.includes("--grammar")) {
    const r = grammarCheck();
    console.log(`grammar: ${r.nodes} nodes of AnTT's, ${r.tags} tags here; ${r.children} children by binds(); ${r.wireTags} wire tags; ${r.places} places by walk(); ${r.mismatches.length} mismatches`);
    for (const m of r.mismatches) console.log(`  ${m}`);
    failed ||= r.mismatches.length > 0;
  }
  process.exit(failed ? 1 : 0);
}

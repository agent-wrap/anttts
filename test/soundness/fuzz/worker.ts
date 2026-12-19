/**
 * One worker of the differential fuzzer. It reads a job file (JSON: a list of
 * fixtures with their seeds), makes each fixture's mutants, and runs each
 * mutant through this repository's kernel (in process) and through AnTT's
 * `antt check` (a child process). It prints one JSON line per mutant.
 *
 *   bun run test/soundness/fuzz/worker.ts JOBFILE
 *
 * Before each mutant it prints `S <id>`, so that the driver can tell which
 * mutant a worker was on if it must stop the worker.
 */

import { mkdirSync, readFileSync, writeFileSync } from "node:fs";
import { join } from "node:path";
import { Kernel } from "../../../src/kernel/kernel.ts";
import { Session } from "../../../src/text/session.ts";
import { mutants, type Op } from "./mutate.ts";

export interface Job {
  readonly fixture: string;
  readonly rel: string;
  readonly seed: number;
  readonly count: number;
  /** Skip this many mutants (after a restart). */
  readonly skip: number;
  readonly ops?: readonly Op[];
}

export interface JobFile {
  readonly antt: string;
  readonly tmp: string;
  readonly tsSteps: number;
  readonly anttSteps: number | null;
  readonly anttTimeoutMs: number;
  readonly withOriginal: boolean;
  readonly jobs: readonly Job[];
}

/** The first n characters of a text, cut between code points (a cut inside a surrogate pair breaks the JSON line). */
const cut = (s: string, n: number): string => Array.from(s).slice(0, n).join("");

export type Verdict = "accept" | "reject" | "limit" | "crash";

export interface Side {
  readonly v: Verdict;
  readonly kind: string | null;
  readonly def?: string | null;
  readonly ms: number;
  readonly note?: string;
}

export function runTs(src: string, steps: number): Side {
  const t0 = performance.now();
  try {
    const out = new Session(new Kernel({ stepLimit: steps })).load(src);
    const ms = Math.round(performance.now() - t0);
    const e = out.error;
    if (e === null) return { v: out.admitted.length > 0 ? "accept" : "reject", kind: out.admitted.length > 0 ? null : "Empty", ms };
    return { v: e.kind === "ResourceLimit" ? "limit" : "reject", kind: e.kind, def: e.definition, ms, note: cut(e.message.split("\n")[0] ?? "", 200) };
  } catch (x) {
    const ms = Math.round(performance.now() - t0);
    const msg = x instanceof Error ? `${x.name}: ${x.message}` : String(x);
    // A stack overflow is a limit, not a verdict.
    if (x instanceof RangeError) return { v: "limit", kind: "Stack", ms, note: cut(msg, 200) };
    return { v: "crash", kind: "Crash", ms, note: cut(`${msg} | ${(x instanceof Error ? x.stack ?? "" : "").split("\n").slice(1, 4).join(" ")}`, 400) };
  }
}

export function runAntt(antt: string, file: string, steps: number | null, timeoutMs: number): Side {
  const t0 = performance.now();
  const args = [antt, "check", ...(steps === null ? [] : ["--step-limit", String(steps)]), file];
  const p = Bun.spawnSync(args, { timeout: timeoutMs, stdout: "pipe", stderr: "pipe" });
  const ms = Math.round(performance.now() - t0);
  const out = `${p.stdout.toString()}\n${p.stderr.toString()}`;
  const kind = /rejected \[([^\]]+)\]/.exec(out)?.[1] ?? null;
  if (p.exitCode === null || p.exitedDueToTimeout === true || (p.signalCode ?? null) !== null) return { v: "limit", kind: "Timeout", ms, note: String(p.signalCode) };
  if (p.exitCode === 0) return { v: "accept", kind: null, ms };
  // A core file with axioms is "refused" unless each axiom is allowed by name; the
  // kernel admitted every item, so that counts as a yes here, as in this repository.
  if (p.exitCode === 1 && kind === null && /: refused, /.test(out) && out.split("\n").every((l) => !/: [A-Z][A-Za-z]+: /.test(l) || l.includes("AxiomNotAccepted"))) {
    return { v: "accept", kind: null, ms, note: "axioms" };
  }
  if (p.exitCode === 1) return { v: "reject", kind, ms, note: cut(out.split("\n").find((l) => l.includes(": ") && !l.startsWith("rejected")) ?? "", 200) };
  if (p.exitCode === 3) return { v: "limit", kind: kind ?? "Limit", ms };
  return { v: "crash", kind: `Exit${p.exitCode}`, ms, note: cut(out, 400) };
}

function main(): void {
  const jf = JSON.parse(readFileSync(process.argv[2]!, "utf8")) as JobFile;
  mkdirSync(jf.tmp, { recursive: true });
  // The process id in the name keeps a stray worker of an earlier run from sharing the file.
  const file = join(jf.tmp, `m${process.pid}.core.antt`);
  for (const job of jf.jobs) {
    const src = readFileSync(job.fixture, "utf8");
    const ms = mutants(src, job.seed, job.count, job.ops);
    const list = jf.withOriginal ? [{ op: "orig", desc: "unchanged", text: src }, ...ms] : ms;
    for (let i = job.skip; i < list.length; i++) {
      const m = list[i]!;
      const id = `${job.rel}#${i}`;
      console.log(`S ${id}`);
      const ts = runTs(m.text, jf.tsSteps);
      writeFileSync(file, m.text);
      const an = runAntt(jf.antt, file, jf.anttSteps, jf.anttTimeoutMs);
      console.log("R " + JSON.stringify({ id, rel: job.rel, i, op: m.op, desc: m.desc, ts, antt: an, text: m.text }));
    }
  }
}

if (import.meta.main) main();

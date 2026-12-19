/**
 * The differential fuzzer's driver: mutates AnTT's fixtures and compares this
 * repository's kernel with AnTT's `antt check` on each mutant.
 *
 *   bun run test/soundness/fuzz/run.ts [--seed=1] [--accept=12] [--reject=4] [--workers=4]
 *       [--area=<name>] [--only=<path part>] [--max-files=N] [--out=/tmp/anttts-fuzz]
 *       [--ts-steps=20000000] [--antt-steps=N] [--antt-timeout=30000] [--hang=180]
 *       [--antt=<path to antt>]
 *
 * Each accept fixture gives `--accept` mutants, each reject fixture `--reject`
 * (and the unchanged fixture runs too, as a control). The seed of a fixture's
 * mutants is the run's seed mixed with a hash of its path, so a run repeats
 * whatever the sharding. At most 4 workers run (each one runs one mutant at a
 * time, first in process and then in one `antt` child).
 *
 * Classes:
 * - both-accept, both-reject (same-kind or other-kind)
 * - ts-yes-antt-no: this kernel accepts and AnTT refuses (a possible wrong yes here)
 * - antt-yes-ts-no: AnTT accepts and this kernel refuses
 * - limit: either side met a limit (steps, time, stack) and the other did not refuse
 * - crash: either side crashed
 *
 * Output: <out>/results.jsonl (every mutant, with its text for the classes
 * that need a look), <out>/finds/<class>/<n>.core.antt, and a table on stdout.
 */

import { appendFileSync, existsSync, mkdirSync, readdirSync, rmSync, statSync, writeFileSync } from "node:fs";
import { join, relative, resolve } from "node:path";
import { hash } from "./mutate.ts";
import { type Job, type JobFile, runAntt, runTs, type Side } from "./worker.ts";

const args = process.argv.slice(2);
const flag = (name: string, dflt: string): string => args.find((a) => a.startsWith(`--${name}=`))?.slice(name.length + 3) ?? dflt;
const ANTT_REPO = resolve(process.env["ANTT_REPO"] ?? join(import.meta.dir, "..", "..", "..", "..", "rattle", "antt"));
const ROOT = process.env["ANTT_FIXTURES"] ?? join(ANTT_REPO, "fixtures");
const seed = Number(flag("seed", "1"));
const perAccept = Number(flag("accept", "12"));
const perReject = Number(flag("reject", "4"));
const workers = Math.min(4, Number(flag("workers", "4")));
const area = flag("area", "");
const only = flag("only", "");
const maxFiles = Number(flag("max-files", "0"));
const out = flag("out", "/tmp/anttts-fuzz");
const antt = flag("antt", join(ANTT_REPO, "target", "release", "antt"));
const hangS = Number(flag("hang", "180"));

if (!existsSync(antt)) throw new Error(`no antt binary at ${antt}: build it with \`cargo build --release -p antt --bin antt\``);

function walk(dir: string): string[] {
  const res: string[] = [];
  for (const name of readdirSync(dir).sort()) {
    const p = join(dir, name);
    if (statSync(p).isDirectory()) res.push(...walk(p));
    else if (name.endsWith(".core.antt")) res.push(p);
  }
  return res;
}

const jobs: Job[] = [];
for (const under of ["accept", "reject"] as const) {
  for (const p of walk(join(ROOT, under))) {
    const rel = relative(ROOT, p);
    if (area !== "" && rel.split("/")[1] !== area) continue;
    if (only !== "" && !rel.includes(only)) continue;
    const count = under === "accept" ? perAccept : perReject;
    jobs.push({ fixture: p, rel, seed: (hash(rel) ^ Math.imul(seed, 0x9e3779b1)) >>> 0, count, skip: 0 });
  }
}
const chosen = maxFiles > 0 ? jobs.filter((_, k) => k % Math.max(1, Math.floor(jobs.length / maxFiles)) === 0).slice(0, maxFiles) : jobs;

rmSync(out, { recursive: true, force: true });
mkdirSync(join(out, "finds"), { recursive: true });
const resultsPath = join(out, "results.jsonl");
writeFileSync(resultsPath, "");

type Cls = "both-accept" | "both-reject" | "both-reject-other-kind" | "ts-yes-antt-no" | "antt-yes-ts-no" | "limit" | "crash";
function classify(ts: Side, an: Side): Cls {
  if (ts.v === "crash" || an.v === "crash") return "crash";
  if (ts.v === "accept" && an.v === "accept") return "both-accept";
  if (ts.v === "reject" && an.v === "reject") return ts.kind === an.kind ? "both-reject" : "both-reject-other-kind";
  if (ts.v === "accept" && an.v === "reject") return "ts-yes-antt-no";
  if (an.v === "accept" && ts.v === "reject") return "antt-yes-ts-no";
  return "limit";
}
const KEEP_TEXT = new Set<Cls>(["ts-yes-antt-no", "antt-yes-ts-no", "crash", "limit"]);

const counts = new Map<string, Map<Cls | "total", number>>();
const bump = (key: string, c: Cls | "total"): void => {
  let m = counts.get(key);
  if (m === undefined) counts.set(key, (m = new Map()));
  m.set(c, (m.get(c) ?? 0) + 1);
};
const findN = new Map<string, number>();
/** Disagreements, run again one at a time after the run (a fault of the harness, such as a shared file, shows as "not repeated"). */
const disagreements: { id: string; cls: Cls; text: string }[] = [];
let done = 0;
const started = performance.now();

function record(line: string): void {
  let r: { id: string; rel: string; op: string; desc: string; ts: Side; antt: Side; text?: string };
  try {
    r = JSON.parse(line);
  } catch (e) {
    appendFileSync(join(out, "bad-lines.txt"), `${String(e)} (length ${line.length})\n${line}\n\n`);
    console.log(`a result line did not parse (length ${line.length}); kept in bad-lines.txt`);
    return;
  }
  const cls = classify(r.ts, r.antt);
  const [under, ar] = r.rel.split("/");
  const key = `${under}/${ar}`;
  const opKey = r.op === "orig" ? "orig" : "mut";
  bump(`${key}|${opKey}`, cls);
  bump(`${key}|${opKey}`, "total");
  bump(`op:${r.op}`, cls);
  bump(`op:${r.op}`, "total");
  const keep = KEEP_TEXT.has(cls);
  if (keep) {
    const n = (findN.get(cls) ?? 0) + 1;
    findN.set(cls, n);
    mkdirSync(join(out, "finds", cls), { recursive: true });
    const head = `-- fuzz: ${r.id} ${r.op} ${r.desc}\n-- ts: ${JSON.stringify(r.ts)}\n-- antt: ${JSON.stringify(r.antt)}\n`;
    writeFileSync(join(out, "finds", cls, `${String(n).padStart(4, "0")}.core.antt`), head + (r.text ?? ""));
    if ((cls === "ts-yes-antt-no" || cls === "antt-yes-ts-no") && r.text !== undefined) disagreements.push({ id: r.id, cls, text: r.text });
    if (cls === "ts-yes-antt-no" || cls === "crash") console.log(`!! ${cls}: ${r.id} ${r.op} ${r.desc} | ts ${r.ts.v} ${r.ts.kind ?? ""} | antt ${r.antt.v} ${r.antt.kind ?? ""}`);
  }
  const { text, ...rest } = r;
  appendFileSync(resultsPath, `${JSON.stringify({ ...rest, cls, ...(keep ? { text } : {}) })}\n`);
  done++;
  if (done % 500 === 0) console.log(`.. ${done} mutants, ${((performance.now() - started) / 1000).toFixed(0)} s`);
}

/** Runs one worker over `list`, restarting it past a mutant on which it hangs. */
async function runWorker(w: number, list: Job[]): Promise<void> {
  let rest = list;
  while (rest.length > 0) {
    const jf: JobFile = { antt, tmp: join(out, `tmp${w}`), tsSteps: Number(flag("ts-steps", "20000000")), anttSteps: flag("antt-steps", "") === "" ? null : Number(flag("antt-steps", "")), anttTimeoutMs: Number(flag("antt-timeout", "30000")), withOriginal: true, jobs: rest };
    const jobPath = join(out, `jobs${w}.json`);
    writeFileSync(jobPath, JSON.stringify(jf));
    const p = Bun.spawn(["bun", "run", join(import.meta.dir, "worker.ts"), jobPath], { stdout: "pipe", stderr: "inherit" });
    let current: string | null = null;
    let last = performance.now();
    let killed = false;
    const timer = setInterval(() => {
      if (performance.now() - last > hangS * 1000) {
        killed = true;
        p.kill(9);
      }
    }, 1000);
    const reader = p.stdout.getReader();
    const dec = new TextDecoder();
    let buf = "";
    for (;;) {
      const { value, done: end } = await reader.read();
      if (end) break;
      buf += dec.decode(value, { stream: true });
      let nl;
      // A long result line sometimes comes without its newline (seen with Bun's console.log
      // into a pipe), so the next "S <id>" line follows its closing brace: split them here.
      buf = buf.replace(/\}S (accept|reject)\//g, "}\nS $1/");
      while ((nl = buf.indexOf("\n")) >= 0) {
        const line = buf.slice(0, nl);
        buf = buf.slice(nl + 1);
        last = performance.now();
        if (line.startsWith("S ")) current = line.slice(2);
        else if (line.startsWith("R {")) {
          record(line.slice(2));
          current = null;
        } else if (line.trim() !== "") console.log(`worker ${w}: ${line.slice(0, 200)}`);
      }
    }
    clearInterval(timer);
    await p.exited;
    if (current === null) {
      if (p.exitCode !== 0) console.log(`worker ${w} exited ${p.exitCode} between mutants`);
      return;
    }
    // The worker stopped on `current` (a hang, or a crash of the process): record it and go on after it.
    const hashAt = current.lastIndexOf("#");
    const rel = current.slice(0, hashAt);
    const i = Number(current.slice(hashAt + 1));
    const side: Side = { v: killed ? "limit" : "crash", kind: killed ? "Hang" : `ProcessExit${p.exitCode}`, ms: hangS * 1000 };
    record(JSON.stringify({ id: current, rel, i, op: "?", desc: "the worker stopped here", ts: side, antt: { v: "limit", kind: "NotRun", ms: 0 } }));
    const k = rest.findIndex((j) => j.rel === rel);
    rest = [{ ...rest[k]!, skip: i + 1 }, ...rest.slice(k + 1)];
  }
}

const shards: Job[][] = Array.from({ length: workers }, () => []);
chosen.forEach((j, k) => shards[k % workers]!.push(j));
console.log(`seed ${seed}: ${chosen.length} fixtures, ${workers} workers, up to ${perAccept}/${perReject} mutants per accept/reject fixture`);
await Promise.all(shards.map((s, w) => runWorker(w, s)));

const CLASSES: Cls[] = ["both-accept", "both-reject", "both-reject-other-kind", "ts-yes-antt-no", "antt-yes-ts-no", "limit", "crash"];
const table: string[] = [];
const hdr = `${"area".padEnd(28)} ${"total".padStart(6)} ${CLASSES.map((c) => c.padStart(c.length)).join(" ")}`;
table.push(hdr);
const tot = new Map<string, number>();
for (const [key, m] of [...counts].filter(([k]) => !k.startsWith("op:")).sort()) {
  table.push(`${key.padEnd(28)} ${String(m.get("total") ?? 0).padStart(6)} ${CLASSES.map((c) => String(m.get(c) ?? 0).padStart(c.length)).join(" ")}`);
  if (key.endsWith("|mut")) for (const [c, n] of m) tot.set(c, (tot.get(c) ?? 0) + n);
}
table.push(`${"total (mutants)".padEnd(28)} ${String(tot.get("total") ?? 0).padStart(6)} ${CLASSES.map((c) => String(tot.get(c) ?? 0).padStart(c.length)).join(" ")}`);
table.push("");
for (const [key, m] of [...counts].filter(([k]) => k.startsWith("op:")).sort()) {
  table.push(`${key.padEnd(28)} ${String(m.get("total") ?? 0).padStart(6)} ${CLASSES.map((c) => String(m.get(c) ?? 0).padStart(c.length)).join(" ")}`);
}
table.push(`\ntime ${((performance.now() - started) / 1000).toFixed(0)} s; results in ${resultsPath}`);
const recheck: string[] = [];
const tmpFile = join(out, "recheck.core.antt");
for (const d of disagreements) {
  const ts = runTs(d.text, Number(flag("ts-steps", "20000000")));
  writeFileSync(tmpFile, d.text);
  const an = runAntt(antt, tmpFile, flag("antt-steps", "") === "" ? null : Number(flag("antt-steps", "")), Number(flag("antt-timeout", "30000")));
  const again = classify(ts, an);
  recheck.push(`${again === d.cls ? "repeated" : "not repeated"} ${d.cls} ${d.id}: ts ${ts.v} ${ts.kind ?? ""} | antt ${an.v} ${an.kind ?? ""}`);
}
table.push(`recheck in isolation: ${recheck.filter((l) => l.startsWith("repeated")).length} of ${disagreements.length} disagreements repeated (details in recheck.txt)`);
writeFileSync(join(out, "recheck.txt"), `${recheck.join("\n")}\n`);
writeFileSync(join(out, "summary.txt"), `${table.join("\n")}\n`);
console.log(table.join("\n"));

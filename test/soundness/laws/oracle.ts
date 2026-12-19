/**
 * AnTT as an oracle for this kernel's conversion. The laws (laws.ts) compare
 * pairs of well-typed closed terms a, b : T. For each pair this program
 * writes the fixture's text with one more definition,
 *
 *   soundnessLawCheck : Path T a b
 *   soundnessLawCheck = ⟨_⟩ a
 *
 * and asks `antt check` about it. AnTT must accept it exactly when this
 * kernel's `conv` said a ≡ b. A pair that this kernel converts and AnTT
 * refuses is a possible wrong yes here. The same text is also checked by this
 * kernel (it must agree with its own `conv`, or the printing is at fault).
 *
 *   bun run test/soundness/laws/oracle.ts [--seed=1] [--area=<name>] [--only=<part>] [--max-files=N]
 *       [--per-file=30] [--workers=4] [--out=/tmp/anttts-oracle] [--antt=<path>]
 */

import { existsSync, mkdirSync, readFileSync, writeFileSync } from "node:fs";
import { join, resolve } from "node:path";
import { Kernel } from "../../../src/kernel/kernel.ts";
import { printTerm } from "../../../src/text/normal.ts";
import { runTs, type Side } from "../fuzz/worker.ts";
import { canon, onFixtures } from "./laws.ts";

const args = process.argv.slice(2);
const flag = (name: string, dflt: string): string => args.find((a) => a.startsWith(`--${name}=`))?.slice(name.length + 3) ?? dflt;
const ANTT_REPO = resolve(process.env["ANTT_REPO"] ?? join(import.meta.dir, "..", "..", "..", "..", "rattle", "antt"));
const ROOT = process.env["ANTT_FIXTURES"] ?? join(ANTT_REPO, "fixtures");
const seed = Number(flag("seed", "1"));
const perFile = Number(flag("per-file", "30"));
const workers = Math.min(4, Number(flag("workers", "4")));
const out = flag("out", "/tmp/anttts-oracle");
const antt = flag("antt", join(ANTT_REPO, "target", "release", "antt"));
const area = flag("area", "");
const only = flag("only", "");
if (!existsSync(antt)) throw new Error(`no antt binary at ${antt}`);

const t0 = performance.now();
const res = onFixtures({ seed, budget: 2_000_000, pool: 40, collect: true, maxFiles: Number(flag("max-files", "0")), ...(area === "" ? {} : { area }), ...(only === "" ? {} : { only }) });
const pairs = res.laws.pairs ?? [];

interface Case {
  readonly n: number;
  readonly where: string;
  readonly conv: boolean;
  readonly text: string;
}
const g = new Kernel().globals;
const cases: Case[] = [];
const perWhere = new Map<string, number>();
const seen = new Set<string>();
let skippedLevels = 0;
let skippedPrint = 0;
for (const p of pairs) {
  const key = `${p.where} ${canon(p.ty)} ${canon(p.a)} ${canon(p.b)}`;
  if (seen.has(key)) continue;
  seen.add(key);
  if ((perWhere.get(p.where) ?? 0) >= perFile) continue;
  // A term at its own level parameters has no closed text.
  if (key.includes('"param":')) {
    skippedLevels++;
    continue;
  }
  let ty: string, a: string, b: string;
  try {
    ty = printTerm(g, p.ty);
    a = printTerm(g, p.a);
    b = printTerm(g, p.b);
  } catch {
    skippedPrint++;
    continue;
  }
  const src = readFileSync(join(ROOT, p.where), "utf8");
  if (src.includes("soundnessLawCheck")) continue;
  perWhere.set(p.where, (perWhere.get(p.where) ?? 0) + 1);
  const text = `${src}\n\nsoundnessLawCheck : Path (${ty}) (${a}) (${b})\nsoundnessLawCheck = ⟨_⟩ ${a}\n`;
  cases.push({ n: cases.length, where: p.where, conv: p.conv, text });
}

async function antTT(file: string): Promise<Side> {
  const t1 = performance.now();
  const p = Bun.spawn([antt, "check", file], { stdout: "pipe", stderr: "pipe" });
  const timer = setTimeout(() => p.kill(9), 30_000);
  const [o, e] = await Promise.all([new Response(p.stdout).text(), new Response(p.stderr).text()]);
  await p.exited;
  clearTimeout(timer);
  const ms = Math.round(performance.now() - t1);
  const all = `${o}\n${e}`;
  const kind = /rejected \[([^\]]+)\]/.exec(all)?.[1] ?? null;
  if (p.exitCode === 0) return { v: "accept", kind: null, ms };
  if (p.exitCode === 1 && kind === null && /: refused, /.test(all) && all.split("\n").every((l) => !/: [A-Z][A-Za-z]+: /.test(l) || l.includes("AxiomNotAccepted"))) return { v: "accept", kind: null, ms, note: "axioms" };
  if (p.exitCode === 1) return { v: "reject", kind, ms, note: (all.split("\n").find((l) => l.includes("soundnessLawCheck") || l.includes(": ")) ?? "").slice(0, 300) };
  if (p.exitCode === 3) return { v: "limit", kind: kind ?? "Limit", ms };
  return { v: p.exitCode === null ? "limit" : "crash", kind: `Exit${p.exitCode}`, ms, note: all.slice(0, 300) };
}

mkdirSync(join(out, "tmp"), { recursive: true });
type Cls = "agree" | "ts-yes-antt-no" | "antt-yes-ts-no" | "ts-text-disagrees" | "print-ambiguous" | "limit" | "crash";
const counts = new Map<Cls, number>();
const findN = new Map<Cls, number>();
const lines: string[] = [];
let next = 0;
async function worker(w: number): Promise<void> {
  const file = join(out, "tmp", `c${w}.core.antt`);
  for (;;) {
    const c = cases[next++];
    if (c === undefined) return;
    writeFileSync(file, c.text);
    const an = await antTT(file);
    const ts = runTs(c.text, 20_000_000);
    const want = c.conv ? "accept" : "reject";
    let cls: Cls;
    if (an.v === "crash" || ts.v === "crash") cls = "crash";
    else if (an.v === "limit" || ts.v === "limit") cls = "limit";
    // printTerm writes a constructor name that several sorts share without its sort; both kernels refuse that text alike
    else if (ts.v === "reject" && an.v === "reject" && ts.kind === "AmbiguousName" && an.kind === "AmbiguousName") cls = "print-ambiguous";
    else if (ts.v !== want) cls = "ts-text-disagrees";
    else if (an.v === want) cls = "agree";
    else cls = c.conv ? "ts-yes-antt-no" : "antt-yes-ts-no";
    counts.set(cls, (counts.get(cls) ?? 0) + 1);
    lines.push(JSON.stringify({ n: c.n, where: c.where, conv: c.conv, ts, antt: an, cls }));
    if (cls !== "agree") {
      const k = (findN.get(cls) ?? 0) + 1;
      findN.set(cls, k);
      mkdirSync(join(out, "finds", cls), { recursive: true });
      writeFileSync(join(out, "finds", cls, `${String(k).padStart(4, "0")}.core.antt`), `-- oracle: ${c.where} conv ${c.conv}\n-- ts: ${JSON.stringify(ts)}\n-- antt: ${JSON.stringify(an)}\n${c.text}`);
      if (cls === "ts-yes-antt-no" || cls === "crash") console.log(`!! ${cls}: ${c.where} (case ${c.n})`);
    }
  }
}
await Promise.all(Array.from({ length: workers }, (_, w) => worker(w)));
writeFileSync(join(out, "results.jsonl"), `${lines.join("\n")}\n`);
const convYes = cases.filter((c) => c.conv).length;
const summary = [
  `seed ${seed}: ${res.files} fixtures, ${pairs.length} pairs compared by the laws, ${cases.length} checked (${convYes} convert, ${cases.length - convYes} do not); skipped: ${skippedLevels} at level parameters, ${skippedPrint} not printable, the rest repeated or over --per-file=${perFile}`,
  ...(["agree", "ts-yes-antt-no", "antt-yes-ts-no", "ts-text-disagrees", "print-ambiguous", "limit", "crash"] as Cls[]).map((c) => `${c.padEnd(18)} ${counts.get(c) ?? 0}`),
  `time ${((performance.now() - t0) / 1000).toFixed(0)} s; details in ${out}`,
].join("\n");
writeFileSync(join(out, "summary.txt"), `${summary}\n`);
console.log(summary);

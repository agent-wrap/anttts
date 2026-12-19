/**
 * A fuzzer aimed at the Kan operations on lines of composite types and V
 * types: coe along `z. C j z`, where C is a composite `hcom S z (Type 0) [φ ↦ y. B] Bool`
 * whose faces mention the line's dimension z and a free dimension j, and
 * whose tube bodies are Bool, `V y Bool Bool notEquiv`, a nested composite,
 * a split over the tube's own face (defined only where that face holds), or
 * a type T bound once by `let` and read by several tubes. Each text asks one
 * conversion question about two coercions and goes to this kernel and to
 * `antt check`; every disagreement is kept.
 *
 *   bun run test/soundness/fuzz/kan.ts [--n=1000] [--seed=1] [--out=/tmp/anttts-kanfuzz]
 *       [--ts-steps=20000000] [--antt=<path to antt>]
 *
 * The prelude (kan-prelude.core.antt) proves that `not` is an equivalence, so
 * every text is closed and transport along `V y Bool Bool notEquiv` computes.
 */

import { existsSync, mkdirSync, readFileSync, writeFileSync } from "node:fs";
import { join, resolve } from "node:path";
import { runAntt, runTs } from "./worker.ts";

const args = process.argv.slice(2);
const flag = (name: string, dflt: string): string => args.find((a) => a.startsWith(`--${name}=`))?.slice(name.length + 3) ?? dflt;
const ANTT_REPO = resolve(process.env["ANTT_REPO"] ?? join(import.meta.dir, "..", "..", "..", "..", "rattle", "antt"));
const antt = flag("antt", join(ANTT_REPO, "target", "release", "antt"));
if (!existsSync(antt)) throw new Error(`no antt binary at ${antt}: build it with \`cargo build --release -p antt --bin antt\``);
const N = Number(flag("n", "1000"));
let seed = Number(flag("seed", "1"));
const out = flag("out", "/tmp/anttts-kanfuzz");
const tsSteps = Number(flag("ts-steps", "20000000"));
mkdirSync(join(out, "finds"), { recursive: true });
const prelude = readFileSync(join(import.meta.dir, "kan-prelude.core.antt"), "utf8");

const rnd = (): number => {
  seed = (seed * 1103515245 + 12345) & 0x7fffffff;
  return seed / 0x7fffffff;
};
const pick = <T>(xs: readonly T[]): T => xs[Math.floor(rnd() * xs.length)] as T;

function atom(vars: readonly string[]): string {
  const l = pick(vars);
  return `${l} = ${pick(["0", "1", "0", "1", ...vars.filter((v) => v !== l)])}`;
}
function cof(vars: readonly string[]): string {
  const r = rnd();
  if (r < 0.6) return atom(vars);
  if (r < 0.8) return `${atom(vars)} ∧ ${atom(vars)}`;
  return `${atom(vars)} ∨ ${atom(vars)}`;
}

let start = "0";
let shared = false;
/** A line of types in y, Bool at y = start, under the face whose disjuncts are `ds`. */
function tubeBody(vars: readonly string[], ds: readonly string[], depth: number): string {
  const r = rnd();
  if (r < 0.12) return "Bool";
  if (r < 0.3 && shared) return "T";
  if (r < 0.5) return "V y Bool Bool notEquiv";
  if (r < 0.65 && depth > 0) {
    const c = cof(vars);
    return `hcom ${start} y (Type 0) [${c} ↦ w. ${tubeBody(vars, c.split(" ∨ "), depth - 1).replaceAll("V y ", "V w ")}] Bool`;
  }
  if (depth <= 0) return "V y Bool Bool notEquiv";
  return "[" + ds.map((d) => `${d} ↦ ${tubeBody(vars, [d], depth - 1)}`).join(" | ") + "]";
}
function composite(vars: readonly string[], s: string): string {
  shared = rnd() < 0.7;
  const t = pick([
    "V z Bool Bool notEquiv",
    "V j Bool Bool notEquiv",
    "V z Bool Bool notEquiv",
    "V j Bool Bool notEquiv",
    `hcom 0 1 (Type 0) [${cof(vars)} ↦ y. V y Bool Bool notEquiv] Bool`,
    `hcom 0 z (Type 0) [${cof(vars)} ↦ y. V y Bool Bool notEquiv] Bool`,
    `hcom 1 j (Type 0) [${cof(vars)} ↦ y. V y Bool Bool notEquiv | ${cof(vars)} ↦ y. Bool] Bool`,
  ]);
  const n = 1 + Math.floor(rnd() * 2);
  const tubes = Array.from({ length: n }, () => {
    const c = cof(vars);
    return `${c} ↦ y. ${tubeBody(vars, c.split(" ∨ "), 2)}`;
  });
  const inner = `hcom ${s} z (Type 0) [${tubes.join(" | ")}] Bool`;
  shared = false;
  return inner.includes(" T") ? `let T : Type 0 = ${t} in ${inner}` : inner;
}
function lineType(vars: readonly string[], s: string): string {
  return rnd() < 0.85 ? composite(vars, s) : "V z Bool Bool notEquiv";
}

const counts: Record<string, number> = {};
const bump = (k: string): void => {
  counts[k] = (counts[k] ?? 0) + 1;
};
const t0 = Date.now();
const vars = ["z", "j"];
const file = join(out, `m${process.pid}.core.antt`);
for (let n = 0; n < N; n++) {
  const s = pick(["0", "1"]);
  start = s;
  const C = lineType(vars, s);
  const r2 = pick(["0", "1", "j"]);
  const b = pick(["true", "false"]);
  const b2 = pick(["true", "false"]);
  const jv = pick(["j", "j", "0", "1"]);
  const kind = pick(["same", "two", "round", "line2"]);
  const along = (line: string, from: string, to: string, arg: string): string => `coe ${from} ${to} (z. ${line} ${jv} z) ${arg}`;
  const lhs = along("C", s, r2, b);
  const rhs =
    kind === "same"
      ? along("C", s, r2, b2)
      : kind === "two"
        ? along("D", s, r2, b2)
        : kind === "round"
          ? along("C", s, r2, `(${along("C", r2, s, `(${along("C", s, r2, b2)})`)})`)
          : along("C", s, r2, `(${along("C", s, s, b2)})`);
  const D = kind === "two" ? lineType(vars, s) : C;
  const text = `${prelude}
C : 𝕀 → 𝕀 → Type 0
C = λ (j : 𝕀) (z : 𝕀). ${C}

D : 𝕀 → 𝕀 → Type 0
D = λ (j : 𝕀) (z : 𝕀). ${D}

claim : (j : 𝕀) → Path (C ${jv} ${r2}) (${lhs}) (${rhs})
claim = λ (j : 𝕀). ⟨_⟩ ${lhs}
`;
  const ts = runTs(text, tsSteps);
  writeFileSync(file, text);
  const an = runAntt(antt, file, null, 60_000);
  const cls =
    ts.v === an.v && (ts.v === "accept" || (ts.v === "reject" && ts.kind !== "Internal"))
      ? `both-${ts.v}`
      : ts.v === "accept" && an.v === "reject"
        ? "ts-yes-antt-no"
        : ts.v === "reject" && an.v === "accept"
          ? "antt-yes-ts-no"
          : `other-${ts.v}-${an.v}${ts.kind === "Internal" ? "-internal" : ""}`;
  bump(cls);
  if (text.includes("let T")) bump(`shared-${cls}`);
  if (cls === "both-reject" && ts.kind !== an.kind) bump("both-reject-other-kind");
  if (!cls.startsWith("both-")) {
    writeFileSync(join(out, "finds", `${String(n).padStart(5, "0")}-${cls}.core.antt`), `-- ts: ${JSON.stringify(ts)}\n-- antt: ${JSON.stringify(an)}\n${text}`);
  }
}
console.log(JSON.stringify({ n: N, seed: Number(flag("seed", "1")), ms: Date.now() - t0, counts }, null, 1));

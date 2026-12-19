/**
 * Mutation testing of the kernel: one change at a time to a refusal site of
 * src/kernel, in a SEPARATE worktree, then the gate, the text attacks and the
 * door tests, one after the other.
 *
 *   bun run test/soundness/mutation/mutate.ts --tree=/tmp/anttts-mut [--list] [--only=<id,id>] [--out=<file.jsonl>]
 *
 * Mutants, each at one site of a file in <tree>/src/kernel:
 *   fail      `fail(…)`, `illSorted(…)`, `bad(…)`, `this.bad(…)` → `(0 && …)`: the refusal never happens
 *   want      `want(c, …)` → `want(true || (c), …)`: the premise is taken as true
 *   true      `return false` → `return true` in conv.ts, cof.ts, check.ts, boundary.ts: a judgment says yes
 *   custom    hand-written changes to code with no refusal site (the list CUSTOM below)
 * A mutant is CAUGHT when any of the three nets fails (or hangs past the time
 * limit); `wrongYes` counts texts meant to be refused that were admitted, and
 * `attackNames` and `doorNames` name the attacks and door tests that failed.
 * The tree's file is put back after each mutant, and at the end.
 */

import { readFileSync, writeFileSync, appendFileSync, readdirSync, realpathSync } from "node:fs";
import { join, resolve } from "node:path";

const args = process.argv.slice(2);
const flag = (n: string): string | undefined => args.find((a) => a.startsWith(`--${n}=`))?.slice(n.length + 3);
const tree = resolve(flag("tree") ?? "/tmp/anttts-mut");
const here = realpathSync(resolve(import.meta.dir, "../../.."));
if (realpathSync(tree) === here) throw new Error("refusing to mutate the main tree: pass --tree=<a separate worktree>");
const out = flag("out");
const only = flag("only")?.split(",");
const limitMs = Number(flag("timeout") ?? "180000");
const KERNEL = join(tree, "src/kernel");

export interface Mutant {
  readonly id: string;
  readonly file: string;
  readonly line: number;
  readonly kind: "fail" | "want" | "true" | "custom";
  readonly at: number;
  readonly before: string;
  readonly after: string;
}

/** The index just past the parenthesis that closes the one at `open`, skipping strings, templates and comments. */
export function closing(src: string, open: number): number {
  let depth = 0;
  const stack: string[] = [];
  for (let k = open; k < src.length; k++) {
    const c = src[k]!;
    const top = stack[stack.length - 1];
    if (top === '"' || top === "'") {
      if (c === "\\") k++;
      else if (c === top) stack.pop();
      continue;
    }
    if (top === "`") {
      if (c === "\\") k++;
      else if (c === "`") stack.pop();
      else if (c === "$" && src[k + 1] === "{") {
        stack.push("{");
        k++;
      }
      continue;
    }
    if (c === "/" && src[k + 1] === "/") {
      k = src.indexOf("\n", k);
      continue;
    }
    if (c === "/" && src[k + 1] === "*") {
      k = src.indexOf("*/", k) + 1;
      continue;
    }
    if (c === '"' || c === "'" || c === "`") stack.push(c);
    else if (c === "{") stack.push("{");
    else if (c === "}") {
      if (top === "{") stack.pop();
    } else if (c === "(") depth++;
    else if (c === ")") {
      depth--;
      if (depth === 0) return k + 1;
    }
  }
  throw new Error(`no closing parenthesis for ${open}`);
}

/** The index of the first comma at the top level of the call whose parenthesis opens at `open`. */
function firstComma(src: string, open: number): number {
  const end = closing(src, open);
  let depth = 0;
  for (let k = open + 1; k < end - 1; k++) {
    const c = src[k]!;
    if (c === '"' || c === "'" || c === "`") {
      // skip a string by finding its end through `closing` on a fake paren is overkill: kernel `want` conditions hold no strings
      continue;
    }
    if (c === "(" || c === "[" || c === "{") depth++;
    else if (c === ")" || c === "]" || c === "}") depth--;
    else if (c === "," && depth === 0) return k;
  }
  throw new Error(`no comma in the call at ${open}`);
}

const lineOf = (src: string, at: number): number => src.slice(0, at).split("\n").length;
const inComment = (src: string, at: number): boolean => {
  const start = src.lastIndexOf("\n", at) + 1;
  const prefix = src.slice(start, at).trimStart();
  return prefix.startsWith("//") || prefix.startsWith("*") || prefix.startsWith("/*") || src.slice(start, at).includes("//");
};

/**
 * Hand-written mutants of code with no refusal site: the controlled-δ attempt
 * that gives up (conv.ts `unfold`, globals.ts `tick`), and the tubes of coe at a
 * line of extension types (kan.ts `coeExt`, eval.ts `system`), and a box made in
 * another branch (eval.ts `refire`). Each applies only where its text occurs
 * exactly once.
 */
const CUSTOM: readonly { file: string; before: string; after: string }[] = [
  // any error in an attempt, not only GiveUp, is taken as a no
  { file: "conv.ts", before: "if (!(e instanceof GiveUp)) throw e;", after: "if (false) throw e;" },
  // a given-up attempt is taken as a yes
  { file: "conv.ts", before: "if (!(e instanceof GiveUp)) throw e;", after: "if (!(e instanceof GiveUp)) throw e;\n          return true;" },
  // the outer attempt's limit is not put back
  { file: "conv.ts", before: "g.attemptUntil = outer;\n", after: "\n" },
  // an inner attempt may outlive the outer one
  { file: "conv.ts", before: "Math.min(outer, g.steps + ATTEMPT)", after: "g.steps + ATTEMPT" },
  // every attempt gives up at once
  { file: "conv.ts", before: "const ATTEMPT = 1 << 12;", after: "const ATTEMPT = 0;" },
  // an attempt never gives up
  { file: "globals.ts", before: "if (this.steps > this.attemptUntil) throw GIVE_UP;", after: "" },
  // coe at a line of extension types (kan.ts `coeExt`, the F5 fix): a tube takes the body of
  // face k of the type at y by its place, as before the fix
  {
    file: "kan.ts",
    before: "start.faces(dims).map((f) => ({\n      cof: f.cof,\n      name: line.name,\n      body: (y) => coe(g, y, s, family, system(g, ext(y).faces(dims))),",
    after: "start.faces(dims).map((f, k) => ({\n      cof: f.cof,\n      name: line.name,\n      body: (y) => coe(g, y, s, family, at(ext(y).faces(dims), k).body()),",
  },
  // a tube reads the boundary of the type at r, not at y
  { file: "kan.ts", before: "system(g, ext(y).faces(dims))", after: "system(g, start.faces(dims))" },
  // a tube takes the first face's body, whichever face holds
  { file: "kan.ts", before: "system(g, ext(y).faces(dims))", after: "at(ext(y).faces(dims), 0).body()" },
  // coe at an extension type with faces is the coe of its family, with no tubes
  { file: "kan.ts", before: "if (free) return moved;", after: "return moved;" },
  // the hcom that puts the boundary back is at the family at r
  { file: "kan.ts", before: "return hcom(g, r, s, ext(s).family(dims), tubes, moved);", after: "return hcom(g, r, s, ext(r).family(dims), tubes, moved);" },
  // a system never picks the face that holds; it stays a split
  { file: "eval.ts", before: "return pickFace(g, faces) ?? { tag: \"Split\", faces };", after: "return { tag: \"Split\", faces };" },
  // a box made in another branch (eval.ts `refire`, the A2 fix): a box whose side is a box does
  // not compute, as before the fix
  {
    file: "eval.ts",
    before: "const side = w.sides.find((x) => holds(g.branch, x.cof));\n    if (side !== undefined) return side.side();\n    return dimEq(g, w.r, w.s) ? w.cap : null;",
    after: "const v = box(g, w.r, w.s, w.type, w.sides, w.cap);\n    return v === w || v.tag === \"Box\" ? null : v;",
  },
  // a box takes its first side, whichever face holds
  { file: "eval.ts", before: "w.sides.find((x) => holds(g.branch, x.cof))", after: "w.sides.find(() => true)" },
  // a box at r = s does not compute to its cap
  { file: "eval.ts", before: "return dimEq(g, w.r, w.s) ? w.cap : null;", after: "return null;" },
];
export function mutants(dir: string): Mutant[] {
  const all: Mutant[] = [];
  for (const name of readdirSync(dir).filter((f) => f.endsWith(".ts")).sort()) {
    const src = readFileSync(join(dir, name), "utf8");
    const push = (kind: Mutant["kind"], at: number, before: string, after: string): void => {
      all.push({ id: `${name.replace(/\.ts$/, "")}:${lineOf(src, at)}:${kind}:${all.filter((m) => m.file === name && m.line === lineOf(src, at) && m.kind === kind).length}`, file: name, line: lineOf(src, at), kind, at, before, after });
    };
    for (const m of src.matchAll(/(this\.bad|\bbad|\billSorted|\bfail)\(/g)) {
      const at = m.index!;
      if (inComment(src, at)) continue;
      const prev = src.slice(Math.max(0, at - 9), at);
      if (/function\s*$/.test(prev) || /private\s*$/.test(prev)) continue;
      if (m[1] === "bad" && src[at - 1] === ".") continue;
      const end = closing(src, at + m[1]!.length);
      const call = src.slice(at, end);
      push("fail", at, call, `(0 && ${call})`);
    }
    for (const m of src.matchAll(/\bwant\(/g)) {
      const at = m.index!;
      if (inComment(src, at) || /function\s*$/.test(src.slice(Math.max(0, at - 9), at))) continue;
      const open = at + 4;
      const comma = firstComma(src, open);
      const cond = src.slice(open + 1, comma);
      push("want", at, `want(${cond},`, `want(true || (${cond}),`);
    }
    if (["conv.ts", "cof.ts", "check.ts", "boundary.ts"].includes(name)) {
      for (const m of src.matchAll(/return false\b/g)) {
        if (inComment(src, m.index!)) continue;
        push("true", m.index!, "return false", "return true");
      }
    }
    for (const c of CUSTOM) {
      if (c.file !== name) continue;
      const at = src.indexOf(c.before);
      if (at >= 0 && src.indexOf(c.before, at + 1) < 0) push("custom", at, c.before, c.after);
    }
  }
  return all;
}

// The worktree is not beside AnTT's checkout, so the gate's own fallback (../rattle/antt) misses
// it there: point it at the checkout beside this repository unless the caller chose one.
const gateEnv: Record<string, string | undefined> =
  process.env["ANTT_FIXTURES"] === undefined && process.env["ANTT_REPO"] === undefined
    ? { ...process.env, ANTT_REPO: resolve(here, "../rattle/antt") }
    : { ...process.env };

function run(cmd: string[]): { code: number | null; out: string; ms: number } {
  const t0 = performance.now();
  const p = Bun.spawnSync(cmd, { cwd: tree, stdout: "pipe", stderr: "pipe", timeout: limitMs, env: gateEnv });
  return { code: p.exitCode, out: `${p.stdout.toString()}\n${p.stderr.toString()}`, ms: performance.now() - t0 };
}

if (import.meta.main) {
  const list = mutants(KERNEL);
  if (args.includes("--list")) {
    for (const m of list) console.log(`${m.id}\t${m.before.split("\n")[0]!.slice(0, 100)}`);
    console.log(`${list.length} mutants`);
    process.exit(0);
  }
  const chosen = only === undefined ? list : list.filter((m) => only.includes(m.id));
  const originals = new Map<string, string>();
  for (const m of chosen) if (!originals.has(m.file)) originals.set(m.file, readFileSync(join(KERNEL, m.file), "utf8"));
  const restore = (): void => {
    for (const [f, s] of originals) writeFileSync(join(KERNEL, f), s);
  };
  process.on("SIGINT", () => {
    restore();
    process.exit(130);
  });
  let caught = 0;
  let n = 0;
  try {
    for (const m of chosen) {
      n++;
      const src = originals.get(m.file)!;
      if (src.slice(m.at, m.at + m.before.length) !== m.before) throw new Error(`site moved: ${m.id}`);
      writeFileSync(join(KERNEL, m.file), src.slice(0, m.at) + m.after + src.slice(m.at + m.before.length));
      const gate = run(["bun", "run", "test/gate.ts", "--all", "--show=400"]);
      const text = run(["bun", "run", "test/soundness/attacks/run.ts", "--quiet"]);
      const doors = run(["bun", "test", "test/soundness/attacks/doors.test.ts"]);
      writeFileSync(join(KERNEL, m.file), src);
      const failed = (r: { code: number | null }): boolean => r.code !== 0;
      const wrongYes =
        (gate.out.match(/expected \[[^\]]*\] in \S+, got accepted/g)?.length ?? 0) + (text.out.match(/expected \[[^\]]*\] in \S+, got accepted/g)?.length ?? 0);
      const row = {
        id: m.id,
        kind: m.kind,
        site: m.before.split("\n")[0]!.slice(0, 160),
        gate: failed(gate),
        gateTimeout: gate.code === null,
        attacks: failed(text),
        doors: failed(doors),
        wrongYes,
        gateFailures: (gate.out.match(/^(\d+) mismatches/m) ?? [])[1] ?? null,
        attackFailures: (text.out.match(/^(\d+) mismatches/m) ?? [])[1] ?? null,
        doorFails: (doors.out.match(/(\d+) fail/) ?? [])[1] ?? null,
        attackNames: [...new Set([...text.out.matchAll(/^\s*(\S+\.core\.antt): expected/gm)].map((x) => x[1]))],
        doorNames: [...new Set([...doors.out.matchAll(/^\(fail\) (.*?)(?: \[[\d.]+m?s\])?$/gm)].map((x) => x[1]))],
        ms: Math.round(gate.ms + text.ms + doors.ms),
      };
      const isCaught = row.gate || row.attacks || row.doors;
      if (isCaught) caught++;
      const lineOut = JSON.stringify(row);
      if (out !== undefined) appendFileSync(out, `${lineOut}\n`);
      console.log(`[${n}/${chosen.length}] ${isCaught ? "caught " : "SURVIVE"} ${m.id} gate=${row.gate} attacks=${row.attacks} doors=${row.doors} wrongYes=${wrongYes} ${row.ms} ms`);
    }
  } finally {
    restore();
  }
  console.log(`caught ${caught} of ${chosen.length}`);
}

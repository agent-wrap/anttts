/**
 * Property tests ("laws") of the kernel on well-typed terms.
 *
 * The terms come from a corpus (the accepted fixtures, or AnTT's std export):
 * every admitted definition, and terms generated from them by their types
 * (an application to an argument of the domain type, an application to an
 * endpoint, `@` at endpoints, `out_s`, a projection). Each law is checked
 * with the kernel's own functions (check, infer, evaluate, conv) and the
 * read-back of src/text/normal.ts.
 *
 * Laws (one counter each):
 * - gen-infer     a generated application infers, at the codomain at the argument
 * - check         a term checks at its type
 * - refl          conversion is reflexive (two separate evaluations)
 * - delta         a definition converts with its body, both ways
 * - sr            subject reduction: the normal form checks at the same type
 * - nf-conv       a term converts with its normal form, both ways
 * - stable        read-back is stable: the normal form of the normal form is itself (up to binder names)
 * - faces         at endpoints where a face of the extension type (or the subtype) holds,
 *                 `@` (or `out_s`) of the term and of its normal form give the face's term
 * - subst         Γ, x : A ⊢ t : B and ⊢ a : A give ⊢ t[a/x] : B[a/x] (a substitution written here, not the kernel's)
 * - subst-beta    (λx. t) a converts with t[a/x]
 * - sym           conversion is symmetric
 * - trans         conversion is transitive
 * - path-iff-conv `⟨_⟩ a : Path T a b` checks exactly when a and b convert (a wrong yes shows here)
 * - sys-iff-conv  `[⊤ ↦ a | ⊤ ↦ b] : T` checks exactly when a and b convert, and then computes to a
 * - sys-face      `[⊥ ↦ b | ⊤ ↦ a]` checks and computes to a
 * - nf-eq-conv    two terms with the same normal form convert
 *
 * Each law instance runs with a fresh step budget; a limit makes it
 * "undecided", not a pass. A kernel refusal where the law wants a yes, or an
 * exception, is a violation.
 *
 *   bun run test/soundness/laws/laws.ts [--corpus=fixtures|std] [--seed=1] [--area=<name>]
 *       [--max-files=N] [--budget=2000000] [--pool=40] [--std=/tmp/antt-std.export] [--std-seeds=400]
 */

import { existsSync, mkdirSync, readdirSync, readFileSync, statSync, writeFileSync } from "node:fs";
import { join, relative, resolve } from "node:path";
import { check, emptyCtx, infer, sortOf } from "../../../src/kernel/check.ts";
import { Branch, holds } from "../../../src/kernel/cof.ts";
import { conv, convTy } from "../../../src/kernel/conv.ts";
import { KernelError, LimitError } from "../../../src/kernel/error.ts";
import { apply, defValue, evaluate, extApp, inst, outS, whnf } from "../../../src/kernel/eval.ts";
import type { Globals } from "../../../src/kernel/globals.ts";
import { Kernel } from "../../../src/kernel/kernel.ts";
import { type Level, levelConst, levelInst, levelParam } from "../../../src/kernel/level.ts";
import { mapSubterms, shift, type Term } from "../../../src/kernel/term.ts";
import type { Val } from "../../../src/kernel/value.ts";
import { readBack } from "../../../src/text/normal.ts";
import { Session } from "../../../src/text/session.ts";
import { rng } from "../fuzz/mutate.ts";

const ANTT_REPO = resolve(process.env["ANTT_REPO"] ?? join(import.meta.dir, "..", "..", "..", "..", "rattle", "antt"));

// ------------------------------------------------------------------ terms, written here

/** t[x/j]: x is closed, so it needs no shifting; variables above j go down by one. */
export function subst(t: Term, x: Term, j = 0): Term {
  if (t.tag === "Var") return t.index === j ? x : t.index > j ? { tag: "Var", index: t.index - 1 } : t;
  return mapSubterms(t, (u, k) => subst(u, x, j + k));
}

const BINDERS = new Set(["Pi", "Lam", "ILam", "CLam", "ExtLam", "Let", "Coe", "FCoe", "TCoe"]);

/** A text of a term that forgets binder names (de Bruijn terms are equal up to α exactly when these are). */
export function canon(t: Term): string {
  return JSON.stringify(t, function (this: Record<string, unknown>, key: string, value: unknown) {
    if (key === "name" && typeof this["tag"] === "string" && BINDERS.has(this["tag"])) return undefined;
    if (key === "name" && !("tag" in this) && "cof" in this && ("body" in this || "tube" in this)) return undefined;
    if (key === "names" && this["tag"] === "Ext" && Array.isArray(value)) return value.length;
    return value;
  });
}

/** A term with its level parameters replaced by `args` (the `level` of `Type` and every `levels` list). */
export function instLevels(t: Term, args: readonly Level[]): Term {
  const walk = (v: unknown): unknown => {
    if (Array.isArray(v)) return v.map(walk);
    if (v === null || typeof v !== "object") return v;
    const o = v as Record<string, unknown>;
    const res: Record<string, unknown> = {};
    for (const [k, x] of Object.entries(o)) {
      if (k === "level" && o["tag"] === "Type") res[k] = levelInst(x as Level, args);
      else if (k === "levels" && Array.isArray(x)) res[k] = x.map((l) => levelInst(l as Level, args));
      else res[k] = walk(x);
    }
    return res;
  };
  return walk(t) as Term;
}

/** Whether a term mentions a variable bound outside it (then it is not closed). */
function closed(t: Term, under = 0): boolean {
  if (t.tag === "Var") return t.index < under;
  let ok = true;
  mapSubterms(t, (u, k) => {
    if (ok && !closed(u, under + k)) ok = false;
    return u;
  });
  return ok;
}

// ------------------------------------------------------------------ the counters

export interface Count {
  decided: number;
  violated: number;
  undecided: number;
  skipped: number;
}

export interface Violation {
  readonly law: string;
  readonly where: string;
  readonly detail: string;
}

/** A pair compared by the path law, kept for oracle.ts (a, b : ty, all closed; conv: this kernel's answer). */
export interface Pair {
  readonly where: string;
  readonly ty: Term;
  readonly a: Term;
  readonly b: Term;
  readonly conv: boolean;
}

export class Laws {
  readonly counts = new Map<string, Count>();
  /** When not null, the pairs of the path law are kept here. */
  pairs: Pair[] | null = null;
  readonly violations: Violation[] = [];
  /** Pairs that convert while their normal forms differ (η can explain that): kept for a look, not violations. */
  readonly suspects: Violation[] = [];
  where = "";
  readonly budget: number;

  constructor(budget: number) {
    this.budget = budget;
  }

  private count(law: string): Count {
    let c = this.counts.get(law);
    if (c === undefined) this.counts.set(law, (c = { decided: 0, violated: 0, undecided: 0, skipped: 0 }));
    return c;
  }

  /** Runs one law instance with a fresh budget in the empty branch. `fn` returns true (holds), false (violated) or "skip". */
  run(g: Globals, law: string, what: () => string, fn: () => boolean | "skip"): boolean | "skip" | "undecided" {
    const c = this.count(law);
    g.steps = 0;
    const saved = g.stepLimit;
    g.stepLimit = this.budget;
    g.branch = Branch.EMPTY;
    try {
      const r = fn();
      if (r === "skip") c.skipped++;
      else {
        c.decided++;
        if (!r) {
          c.violated++;
          this.violations.push({ law, where: this.where, detail: what() });
        }
      }
      return r;
    } catch (e) {
      if (e instanceof LimitError || e instanceof RangeError) {
        c.undecided++;
        return "undecided";
      }
      c.decided++;
      c.violated++;
      const msg = e instanceof KernelError ? `refused [${e.kind}] ${e.message.slice(0, 300)}` : `exception ${e instanceof Error ? `${e.message} ${(e.stack ?? "").split("\n").slice(1, 4).join(" ")}` : String(e)}`.slice(0, 500);
      this.violations.push({ law, where: this.where, detail: `${what()}: ${msg}` });
      return false;
    } finally {
      g.stepLimit = saved;
      g.branch = Branch.EMPTY;
    }
  }

  /** Like `run`, for a computation whose result later laws use; a limit or an error gives null (counted under `law`). */
  value<T>(g: Globals, law: string, what: () => string, fn: () => T): T | null {
    let out: T | null = null;
    const r = this.run(g, law, what, () => {
      out = fn();
      return true;
    });
    return r === true ? out : null;
  }
}

// ------------------------------------------------------------------ elements

interface Element {
  readonly term: Term;
  readonly ty: Val;
  readonly label: string;
  /** For a definition: its name (for the delta and substitution laws). */
  readonly def?: string;
  /** For a definition at given levels (absent: at its own level parameters). */
  readonly levels?: readonly Level[];
}

const show = (t: Term): string => {
  const s = canon(t);
  return s.length > 300 ? `${s.slice(0, 300)}…` : s;
};

const ev = (g: Globals, t: Term): Val => evaluate(g, { env: [], levels: null }, t);

function shuffle<T>(r: () => number, xs: readonly T[]): T[] {
  const a = [...xs];
  for (let i = a.length - 1; i > 0; i--) {
    const j = Math.floor(r() * (i + 1));
    [a[i], a[j]] = [a[j]!, a[i]!];
  }
  return a;
}

const I0: Term = { tag: "I0" };
const I1: Term = { tag: "I1" };

/** The closed types of pool elements, as elements themselves (arguments for a domain that is a universe). */
function typeElements(g: Globals, L: Laws, pool: readonly Element[], max: number): Element[] {
  const out: Element[] = [];
  const seen = new Set<string>();
  for (const e of pool) {
    if (out.length >= max) break;
    const t = L.value(g, "type-elem", () => e.label, () => readBack(g, 0, e.ty, null));
    if (t === null || !closed(t)) continue;
    const key = canon(t);
    if (seen.has(key)) continue;
    seen.add(key);
    // A pretype (a function type over 𝕀, 𝔽 or [φ]) is not a term: no element.
    let ty: Val | null = null;
    L.run(g, "type-elem", () => `type of ${e.label}`, () => {
      try {
        ty = infer(g, emptyCtx, t);
        return true;
      } catch (x) {
        if (x instanceof KernelError && x.kind === "IllSorted") return "skip";
        throw x;
      }
    });
    if (ty !== null) out.push({ term: t, ty, label: `type of ${e.label}` });
  }
  return out;
}

/** Generated terms of one round: applications, `@` and `out_s`, projections; each typed by `infer`. */
function generate(g: Globals, L: Laws, pool: Element[], r: () => number, max: number): Element[] {
  const cands: { term: Term; want: Val | null; label: string }[] = [];
  const args = [...pool, ...typeElements(g, L, pool, 20)];
  for (const f of shuffle(r, pool)) {
    if (cands.length >= max * 3) break;
    const w = L.value(g, "gen-whnf", () => f.label, () => whnf(g, f.ty));
    if (w === null) continue;
    if (w.tag === "Pi") {
      const dom = whnf(g, w.dom);
      if (dom.tag === "I") {
        for (const d of [I0, I1]) cands.push({ term: { tag: "App", fn: f.term, arg: d }, want: inst(g, w.cod, ev(g, d)), label: `${f.label} ${d.tag === "I0" ? 0 : 1}` });
      } else if (dom.tag === "F") {
        cands.push({ term: { tag: "App", fn: f.term, arg: { tag: "CofTop" } }, want: inst(g, w.cod, { tag: "CofTop" }), label: `${f.label} ⊤` });
      } else if (dom.tag === "PrfTy") {
        if (holds(Branch.EMPTY, dom.cof)) cands.push({ term: { tag: "App", fn: f.term, arg: { tag: "Prf" } }, want: inst(g, w.cod, { tag: "Prf" }), label: `${f.label} *` });
      } else {
        let n = 0;
        for (const a of shuffle(r, args)) {
          if (n >= 3) break;
          const ok = L.value(g, "gen-match", () => `${f.label} / ${a.label}`, () => convTy(g, 0, dom, a.ty));
          if (ok !== true) continue;
          n++;
          cands.push({ term: { tag: "App", fn: f.term, arg: a.term }, want: L.value(g, "gen-match", () => f.label, () => inst(g, w.cod, ev(g, a.term))), label: `(${f.label}) (${a.label})` });
        }
      }
    } else if (w.tag === "ExtTy" && w.names.length <= 3) {
      for (let k = 0; k < 2; k++) {
        const dims = w.names.map(() => (r() < 0.5 ? I0 : I1));
        cands.push({ term: { tag: "ExtApp", term: f.term, dims }, want: null, label: `${f.label} @ ${dims.map((d) => (d.tag === "I0" ? 0 : 1)).join(" ")}` });
      }
    } else if (w.tag === "SubTy") {
      cands.push({ term: { tag: "OutS", term: f.term }, want: w.type, label: `out_s (${f.label})` });
    } else if (w.tag === "RecTy") {
      for (const name of w.names) cands.push({ term: { tag: "Proj", term: f.term, field: name }, want: null, label: `(${f.label}).${name}` });
    } else if (w.tag === "Former" && w.kind === "record") {
      const rec = g.record(w.name);
      for (const fd of rec?.fields ?? []) cands.push({ term: { tag: "Proj", term: f.term, field: fd.name }, want: null, label: `(${f.label}).${fd.name}` });
    }
  }
  const out: Element[] = [];
  for (const c of shuffle(r, cands).slice(0, max)) {
    let ty: Val | null = null;
    L.run(g, "gen-infer", () => `${c.label} = ${show(c.term)}`, () => {
      ty = infer(g, emptyCtx, c.term);
      return c.want === null ? true : convTy(g, 0, ty, c.want);
    });
    if (ty !== null) out.push({ term: c.term, ty, label: c.label });
  }
  return out;
}

// ------------------------------------------------------------------ the laws

/** The laws on one set of admitted definitions (one fixture, or a sample of std). */
export function lawsOn(kernel: Kernel, names: readonly string[], L: Laws, seed: number, poolMax: number): void {
  const g = kernel.globals;
  const r = rng(seed);
  const pool: Element[] = [];
  for (const name of names) {
    const d = g.def(name);
    if (d === undefined) continue;
    const term: Term = { tag: "Def", name, levels: d.levelParams.map((_, k) => levelParam(k)) };
    // The type of a reference, as the kernel gives it: a sealed constant at `Sub A [φ]` is used at A (sealed.md).
    const ty = L.value(g, "seed", () => name, () => infer(g, emptyCtx, term));
    if (ty !== null) pool.push({ term, ty, label: name, def: name });
    if (d.levelParams.length > 0) {
      const zeros = d.levelParams.map(() => levelConst(0));
      const term0: Term = { tag: "Def", name, levels: zeros };
      const ty0 = L.value(g, "seed", () => `${name}@0`, () => infer(g, emptyCtx, term0));
      if (ty0 !== null) pool.push({ term: term0, ty: ty0, label: `${name}@0`, def: name, levels: zeros });
    }
  }
  const seeds = pool.length;
  for (let round = 0; round < 2 && pool.length < poolMax * 2; round++) pool.push(...generate(g, L, pool, r, poolMax));

  const nfs = new Map<Element, Term>();
  for (const e of pool) {
    const what = () => `${e.label} = ${show(e.term)}`;
    L.run(g, "check", what, () => {
      check(g, emptyCtx, e.term, e.ty);
      return true;
    });
    L.run(g, "refl", what, () => conv(g, 0, e.ty, ev(g, e.term), ev(g, e.term)));
    const d = e.def === undefined ? undefined : g.def(e.def);
    if (d !== undefined && d.body !== null && !d.sealed) {
      const lv = e.levels ?? d.levelParams.map((_, k) => levelParam(k));
      const body = e.levels === undefined ? d.body : instLevels(d.body, e.levels);
      L.run(g, "delta", what, () => conv(g, 0, e.ty, defValue(g, d.name, lv), ev(g, body)) && conv(g, 0, e.ty, ev(g, body), ev(g, e.term)));
    }
    const nf = L.value(g, "nf", what, () => readBack(g, 0, ev(g, e.term), e.ty));
    if (nf === null) continue;
    nfs.set(e, nf);
    const whatNf = () => `${e.label}; nf ${show(nf)}`;
    L.run(g, "sr", whatNf, () => {
      check(g, emptyCtx, nf, e.ty);
      return true;
    });
    L.run(g, "nf-conv", whatNf, () => conv(g, 0, e.ty, ev(g, e.term), ev(g, nf)) && conv(g, 0, e.ty, ev(g, nf), ev(g, e.term)));
    L.run(g, "stable", whatNf, () => {
      const again = readBack(g, 0, ev(g, nf), e.ty);
      return canon(again) === canon(nf) || (() => {
        L.suspects.push({ law: "stable-detail", where: L.where, detail: `${e.label}: nf ${show(nf)} / again ${show(again)}` });
        return false;
      })();
    });
    facesLaw(g, L, e, nf);
  }
  if (seeds > 0) substLaw(g, L, pool.slice(0, seeds), [...pool, ...typeElements(g, L, pool, 20)], r);
  pairLaws(g, L, pool, nfs, r);
}

function facesLaw(g: Globals, L: Laws, e: Element, nf: Term): void {
  const w = L.value(g, "faces-whnf", () => e.label, () => whnf(g, e.ty));
  if (w === null) return;
  if (w.tag === "ExtTy" && w.names.length <= 3) {
    const n = w.names.length;
    for (let bits = 0; bits < 1 << n; bits++) {
      const dims: Val[] = Array.from({ length: n }, (_, k) => ((bits >> k) & 1 ? { tag: "I1" } : { tag: "I0" }));
      const label = () => `${e.label} @ ${dims.map((d) => (d.tag === "I0" ? 0 : 1)).join(" ")}; nf ${show(nf)}`;
      L.run(g, "faces", label, () => {
        const faces = w.faces(dims).filter((f) => holds(Branch.EMPTY, f.cof));
        if (faces.length === 0) return "skip";
        const fam = w.family(dims);
        return faces.every((f) => conv(g, 0, fam, extApp(g, ev(g, nf), dims), f.body()) && conv(g, 0, fam, extApp(g, ev(g, e.term), dims), f.body()));
      });
    }
  } else if (w.tag === "SubTy") {
    L.run(g, "faces", () => `out_s ${e.label}; nf ${show(nf)}`, () => {
      if (!holds(Branch.EMPTY, w.cof)) return "skip";
      return conv(g, 0, w.type, outS(g, ev(g, nf), w), w.bdry()) && conv(g, 0, w.type, outS(g, ev(g, e.term), w), w.bdry());
    });
  }
}

/** Substitution: peel up to three λs of a definition's body against its Π type, with closed arguments. */
function substLaw(g: Globals, L: Laws, defs: readonly Element[], pool: readonly Element[], r: () => number): void {
  for (const e of defs) {
    const d = e.def === undefined ? undefined : g.def(e.def);
    if (d === undefined || d.body === null || d.sealed) continue;
    let t: Term = e.levels === undefined ? d.body : instLevels(d.body, e.levels);
    let T: Term = e.levels === undefined ? d.type : instLevels(d.type, e.levels);
    let fnTerm: Term = e.term;
    for (let step = 0; step < 3; step++) {
      if (T.tag !== "Pi") break;
      const dom = T.dom;
      let args: Term[] = [];
      if ((t.tag === "ILam" || t.tag === "Lam") && dom.tag === "I") args = [I0, I1];
      else if (t.tag === "Lam" && closed(dom)) {
        const dv = L.value(g, "subst-dom", () => e.label, () => ev(g, dom));
        if (dv === null) break;
        for (const a of shuffle(r, pool)) {
          if (args.length >= 2) break;
          if (!closed(a.term)) continue;
          if (L.value(g, "subst-dom", () => `${e.label} / ${a.label}`, () => convTy(g, 0, dv, a.ty)) === true) args.push(a.term);
        }
      } else break;
      if (args.length === 0 || (t.tag !== "Lam" && t.tag !== "ILam")) break;
      const body = t.body;
      const cod = T.cod;
      for (const x of args) {
        const t2 = subst(body, x);
        const T2 = subst(cod, x);
        const what = () => `${e.label} at ${show(x)}: t[x] ${show(t2)}`;
        L.run(g, "subst", what, () => {
          check(g, emptyCtx, t2, ev(g, T2));
          return true;
        });
        const f = fnTerm;
        L.run(g, "subst-beta", what, () => conv(g, 0, ev(g, T2), apply(g, ev(g, f), ev(g, x)), ev(g, t2)));
      }
      const x = args[Math.floor(r() * args.length)]!;
      fnTerm = { tag: "App", fn: fnTerm, arg: x };
      t = subst(body, x);
      T = subst(cod, x);
    }
  }
}

function pairLaws(g: Globals, L: Laws, pool: readonly Element[], nfs: Map<Element, Term>, r: () => number): void {
  // Groups of elements whose types convert, at most 8 each.
  const groups: Element[][] = [];
  for (const e of shuffle(r, pool)) {
    let placed = false;
    for (const grp of groups) {
      if (grp.length >= 8) continue;
      const same = L.value(g, "group", () => `${e.label} ~ ${grp[0]!.label}`, () => convTy(g, 0, grp[0]!.ty, e.ty));
      if (same === true) {
        grp.push(e);
        placed = true;
        break;
      }
    }
    if (!placed && groups.length < 40) groups.push([e]);
  }
  for (const grp of groups) {
    if (grp.length < 2) {
      if (grp.length === 1) sysFace(g, L, grp[0]!, grp[0]!);
      continue;
    }
    const pairs: [Element, Element][] = [];
    for (const a of grp) for (const b of grp) if (a !== b) pairs.push([a, b]);
    const cache = new Map<string, boolean | null>();
    const cv = (a: Element, b: Element): boolean | null => {
      const key = `${grp.indexOf(a)},${grp.indexOf(b)}`;
      if (!cache.has(key)) cache.set(key, L.value(g, "conv", () => `${a.label} ≡ ${b.label}`, () => conv(g, 0, a.ty, ev(g, a.term), ev(g, b.term))));
      return cache.get(key)!;
    };
    for (const [a, b] of shuffle(r, pairs).slice(0, 12)) {
      const ab = cv(a, b);
      const ba = cv(b, a);
      const what = () => `${a.label} = ${show(a.term)} / ${b.label} = ${show(b.term)}`;
      L.run(g, "sym", what, () => (ab === null || ba === null ? "skip" : ab === ba));
      if (ab === null) continue;
      L.run(g, "path-iff-conv", what, () => {
        const tyTerm = readBack(g, 0, a.ty, null);
        if (!closed(tyTerm)) return "skip";
        const i = { tag: "Var", index: 0 } as const;
        const path: Term = {
          tag: "Ext",
          names: ["_"],
          family: shift(tyTerm, 1),
          faces: [
            { cof: { tag: "CofEq", left: i, right: I0 }, body: shift(a.term, 1) },
            { cof: { tag: "CofEq", left: i, right: I1 }, body: shift(b.term, 1) },
          ],
        };
        // A Path at a pretype (a function type over 𝕀, 𝔽 or [φ]) is ill-sorted in both kernels: no instance.
        try {
          sortOf(g, emptyCtx, path);
        } catch (e) {
          if (e instanceof KernelError && e.kind === "IllSorted") return "skip";
          throw e;
        }
        if (L.pairs !== null) L.pairs.push({ where: L.where, ty: tyTerm, a: a.term, b: b.term, conv: ab });
        let yes: boolean;
        try {
          check(g, emptyCtx, { tag: "ExtLam", name: "_", body: shift(a.term, 1) }, ev(g, path));
          yes = true;
        } catch (e) {
          if (!(e instanceof KernelError) || e.kind === "Internal") throw e;
          yes = false;
        }
        return yes === ab;
      });
      L.run(g, "sys-iff-conv", what, () => {
        const sys: Term = { tag: "Sys", faces: [{ cof: { tag: "CofTop" }, body: a.term }, { cof: { tag: "CofTop" }, body: b.term }] };
        let yes: boolean;
        try {
          check(g, emptyCtx, sys, a.ty);
          yes = true;
        } catch (e) {
          if (!(e instanceof KernelError) || e.kind === "Internal") throw e;
          yes = false;
        }
        if (yes !== ab) return false;
        return !yes || conv(g, 0, a.ty, ev(g, sys), ev(g, a.term));
      });
      sysFace(g, L, a, b);
      const na = nfs.get(a);
      const nb = nfs.get(b);
      if (na !== undefined && nb !== undefined) {
        const eq = canon(na) === canon(nb);
        L.run(g, "nf-eq-conv", what, () => (eq ? ab : "skip"));
        if (!eq && ab) L.suspects.push({ law: "conv-yes-nf-differ", where: L.where, detail: `${what()}; nfs ${show(na)} / ${show(nb)}` });
      }
    }
    const triples: [Element, Element, Element][] = [];
    for (const a of grp) for (const b of grp) for (const c of grp) if (a !== b && b !== c && a !== c) triples.push([a, b, c]);
    for (const [a, b, c] of shuffle(r, triples).slice(0, 12)) {
      L.run(g, "trans", () => `${a.label} / ${b.label} / ${c.label}`, () => {
        const ab = cv(a, b);
        const bc = cv(b, c);
        if (ab !== true || bc !== true) return "skip";
        const ac = cv(a, c);
        return ac === null ? "skip" : ac;
      });
    }
  }
}

/** `[⊥ ↦ b | ⊤ ↦ a]` checks at a's type and computes to a. */
function sysFace(g: Globals, L: Laws, a: Element, b: Element): void {
  L.run(g, "sys-face", () => `${a.label} / ${b.label}`, () => {
    const sys: Term = { tag: "Sys", faces: [{ cof: { tag: "CofBot" }, body: b.term }, { cof: { tag: "CofTop" }, body: a.term }] };
    check(g, emptyCtx, sys, a.ty);
    return conv(g, 0, a.ty, ev(g, sys), ev(g, a.term));
  });
}

// ------------------------------------------------------------------ the corpora

function walk(dir: string): string[] {
  const out: string[] = [];
  for (const name of readdirSync(dir).sort()) {
    const p = join(dir, name);
    if (statSync(p).isDirectory()) out.push(...walk(p));
    else if (name.endsWith(".core.antt")) out.push(p);
  }
  return out;
}

export interface Options {
  readonly seed: number;
  readonly budget: number;
  readonly pool: number;
  readonly area?: string;
  readonly only?: string;
  readonly maxFiles?: number;
  readonly root?: string;
  /** Keep the pairs of the path law (for oracle.ts). */
  readonly collect?: boolean;
}

/** The laws over the accepted fixtures. */
export function onFixtures(o: Options): { laws: Laws; files: number; slowest: [string, number][] } {
  const root = o.root ?? process.env["ANTT_FIXTURES"] ?? join(ANTT_REPO, "fixtures");
  let files = walk(join(root, "accept")).filter((p) => {
    const rel = relative(root, p);
    return (o.area === undefined || rel.split("/")[1] === o.area) && (o.only === undefined || rel.includes(o.only));
  });
  if (o.maxFiles !== undefined && o.maxFiles > 0) {
    const step = Math.max(1, Math.floor(files.length / o.maxFiles));
    files = files.filter((_, k) => k % step === 0).slice(0, o.maxFiles);
  }
  const L = new Laws(o.budget);
  if (o.collect === true) L.pairs = [];
  const times: [string, number][] = [];
  for (const p of files) {
    const rel = relative(root, p);
    const t0 = performance.now();
    const kernel = new Kernel();
    const out = new Session(kernel).load(readFileSync(p, "utf8"));
    if (out.error !== null) continue;
    L.where = rel;
    lawsOn(kernel, out.admitted, L, (o.seed * 7919 + rel.length * 31 + rel.charCodeAt(rel.length - 12)) >>> 0, o.pool);
    times.push([rel, Math.round(performance.now() - t0)]);
  }
  return { laws: L, files: files.length, slowest: times.sort((a, b) => b[1] - a[1]).slice(0, 8) };
}

export function table(L: Laws): string {
  const rows = [`${"law".padEnd(16)} ${"decided".padStart(9)} ${"violated".padStart(9)} ${"undecided".padStart(10)} ${"skipped".padStart(8)}`];
  const tot: Count = { decided: 0, violated: 0, undecided: 0, skipped: 0 };
  const helpers = new Set(["seed", "gen-whnf", "gen-match", "nf", "faces-whnf", "subst-dom", "group", "conv", "type-elem"]);
  for (const [law, c] of [...L.counts].sort()) {
    if (helpers.has(law)) continue;
    rows.push(`${law.padEnd(16)} ${String(c.decided).padStart(9)} ${String(c.violated).padStart(9)} ${String(c.undecided).padStart(10)} ${String(c.skipped).padStart(8)}`);
    for (const k of Object.keys(tot) as (keyof Count)[]) tot[k] += c[k];
  }
  rows.push(`${"total".padEnd(16)} ${String(tot.decided).padStart(9)} ${String(tot.violated).padStart(9)} ${String(tot.undecided).padStart(10)} ${String(tot.skipped).padStart(8)}`);
  const help = [...L.counts].filter(([k]) => helpers.has(k)).map(([k, c]) => `${k} ${c.decided - c.violated}/${c.decided}${c.undecided > 0 ? ` (${c.undecided} at a limit)` : ""}`);
  rows.push(`helpers (not laws): ${help.join(", ")}`);
  return rows.join("\n");
}

async function main(): Promise<void> {
  const args = process.argv.slice(2);
  const flag = (name: string, dflt: string): string => args.find((a) => a.startsWith(`--${name}=`))?.slice(name.length + 3) ?? dflt;
  const seed = Number(flag("seed", "1"));
  const budget = Number(flag("budget", "2000000"));
  const pool = Number(flag("pool", "40"));
  const corpus = flag("corpus", "fixtures");
  const outDir = flag("out", "/tmp/anttts-laws");
  const t0 = performance.now();
  let L: Laws;
  let what: string;
  if (corpus === "std") {
    const path = flag("std", process.env["ANTT_STD_EXPORT"] ?? "/tmp/antt-std.export");
    if (!existsSync(path)) throw new Error(`no export at ${path}`);
    const { loadExportBytes } = await import("../../../src/export/load.ts");
    const { readExportFile } = await import("../../../src/export/host.ts");
    const kernel = new Kernel();
    const out = loadExportBytes(kernel, readExportFile(path));
    if (out.error !== null) throw new Error(`the export did not load: ${JSON.stringify(out.error)}`);
    L = new Laws(budget);
    const r = rng(seed);
    const names = out.admitted.filter((n) => kernel.globals.def(n) !== undefined);
    const nSeeds = Number(flag("std-seeds", "400"));
    // Batches of related items: a run of consecutive names (one module's items, mostly) per batch.
    const batch = 20;
    for (let b = 0; b < nSeeds / batch; b++) {
      const start = Math.floor(r() * Math.max(1, names.length - batch));
      const chosen = names.slice(start, start + batch);
      L.where = `std[${start}..${start + batch}] ${chosen[0]}`;
      lawsOn(kernel, chosen, L, (seed * 104729 + b) >>> 0, pool);
    }
    what = `std: ${out.admitted.length} items admitted, ${nSeeds} sampled in batches of ${batch}`;
  } else {
    const area = flag("area", "");
    const only = flag("only", "");
    const res = onFixtures({ seed, budget, pool, ...(area === "" ? {} : { area }), ...(only === "" ? {} : { only }), maxFiles: Number(flag("max-files", "0")) });
    L = res.laws;
    what = `fixtures: ${res.files} accepted fixtures; slowest ${res.slowest.map(([p, ms]) => `${p} ${ms} ms`).join(", ")}`;
  }
  mkdirSync(outDir, { recursive: true });
  writeFileSync(join(outDir, `violations-${corpus}-${seed}.jsonl`), L.violations.map((v) => JSON.stringify(v)).join("\n"));
  writeFileSync(join(outDir, `suspects-${corpus}-${seed}.jsonl`), L.suspects.map((v) => JSON.stringify(v)).join("\n"));
  console.log(`seed ${seed}, budget ${budget} steps per instance, ${what}`);
  console.log(table(L));
  console.log(`suspects (convert, normal forms differ; η can explain it): ${L.suspects.filter((s) => s.law === "conv-yes-nf-differ").length}`);
  console.log(`time ${((performance.now() - t0) / 1000).toFixed(1)} s; details in ${outDir}`);
  for (const v of L.violations.slice(0, 30)) console.log(`VIOLATION ${v.law} in ${v.where}: ${v.detail.slice(0, 600)}`);
}

if (import.meta.main) await main();

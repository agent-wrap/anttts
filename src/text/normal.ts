/**
 * Normal forms, for the `-- nf:` sidecars of the fixtures (antt-text
 * session.rs `normal_form`; print.rs). Untrusted, and free of I/O.
 *
 * `readBack` turns a value back into a term with everything computed: β,
 * every definition unfolded, ι, projections, and every split, `@` and
 * `out_s` that computes in the branch it is read under. It does no
 * η-expansion. It gives the variables it binds their types where it knows
 * them (from the Π type a λ is read at), because an `@` on a variable
 * computes at a face only when the variable's type is known.
 *
 * Under a hypothesis `[φ]` that has several clauses, a body is read once in
 * each clause and written as a system over the clauses (antt-values
 * read.rs). A dimension is written as its representative in the branch.
 *
 * `printTerm` writes a term in the core text format, as AnTT's printer does,
 * so that the text reads back as the same term.
 */

import { Branch, clauses, dimKey } from "../kernel/cof.ts";
import { LimitError } from "../kernel/error.ts";
import { defValue, evaluate, extend, extFaces, extFamily, inst, whnf } from "../kernel/eval.ts";
import type { Globals } from "../kernel/globals.ts";
import type { Kernel } from "../kernel/kernel.ts";
import { levelParam, type Level } from "../kernel/level.ts";
import { subterms, type BoxSide, type Face, type Term, type TubeTerm } from "../kernel/term.ts";
import { INTERVAL, PRF, variable, type Frame, type KanHead, type Tube, type Val } from "../kernel/value.ts";
import { isForbidden, isIdentChar, isKeyword } from "./lexer.ts";

/** The type a read-back gives a variable whose type it does not know. */
const UNTYPED: Val = { tag: "Type", level: { base: 0, terms: [] } };
const COF_SORT: Val = { tag: "F" };

const app1 = (fn: Term, arg: Term): Term => ({ tag: "App", fn, arg });

/** The conjunction of a clause's atoms, as written: ⊤ for none. */
function conjunction(g: Globals, depth: number, atoms: readonly Val[]): Term {
  if (atoms.length === 0) return { tag: "CofTop" };
  return atoms.map((a) => readBack(g, depth, a)).reduce((l, r) => ({ tag: "CofAnd", left: l, right: r }));
}

/**
 * `read` under each clause of φ in the current branch: the one reading when
 * there is one clause, else a system over the clauses, whose faces are read
 * at `depth` in the outer branch. No clause: the empty system.
 */
function underClauses(g: Globals, depth: number, phi: Val, read: () => Term): Term {
  const cls = clauses(g, g.branch, phi);
  const first = cls[0];
  if (cls.length === 1 && first !== undefined) return g.withBranch(first.branch, read);
  const faces: Face[] = cls.map((cl) => ({ cof: conjunction(g, depth, cl.atoms), body: g.withBranch(cl.branch, read) }));
  return { tag: "Sys", faces };
}

/** A dimension, as its representative in the current branch. */
function readDim(g: Globals, depth: number, v: Val): Term {
  const key = g.branch.find(dimKey(v));
  if (key === "0") return { tag: "I0" };
  if (key === "1") return { tag: "I1" };
  return { tag: "Var", index: depth - 1 - Number(key.slice(1)) };
}

const isEndpoint = (t: Term): boolean => t.tag === "I0" || t.tag === "I1";

/** The Π type `ty` at the argument `x`, or `null` when `ty` is unknown or no Π. */
function codAt(g: Globals, ty: Val | null, x: Val): Val | null {
  if (ty === null) return null;
  const p = whnf(g, ty);
  return p.tag === "Pi" ? inst(g, p.cod, x) : null;
}

/** The term for `v` under `depth` variables, with everything computed; `ty` is its type if known. */
export function readBack(g: Globals, depth: number, v: Val, ty: Val | null = null): Term {
  const w = whnf(g, v);
  const fresh = (type: Val): Val => variable(depth, type);
  switch (w.tag) {
    case "Type":
      return { tag: "Type", level: w.level };
    case "Pi": {
      const dom = whnf(g, w.dom);
      const domTerm = readBack(g, depth, w.dom);
      if (dom.tag === "PrfTy") {
        const cod = underClauses(g, depth + 1, dom.cof, () => readBack(g, depth + 1, inst(g, w.cod, PRF)));
        return { tag: "Pi", name: w.name, dom: domTerm, cod };
      }
      return { tag: "Pi", name: w.name, dom: domTerm, cod: readBack(g, depth + 1, inst(g, w.cod, fresh(w.dom))) };
    }
    case "Lam": {
      const s = w.sort;
      if (s.tag === "Prf") {
        const cof = readBack(g, depth, s.cof);
        const body = underClauses(g, depth + 1, s.cof, () => readBack(g, depth + 1, inst(g, w.body, PRF), codAt(g, ty, PRF)));
        return { tag: "LamP", cof, body };
      }
      const p = ty === null ? null : whnf(g, ty);
      const x = fresh(s.tag === "I" ? INTERVAL : s.tag === "F" ? COF_SORT : p?.tag === "Pi" ? p.dom : UNTYPED);
      const body = readBack(g, depth + 1, inst(g, w.body, x), codAt(g, ty, x));
      const tag = s.tag === "I" ? "ILam" : s.tag === "F" ? "CLam" : "Lam";
      return { tag, name: w.name, body };
    }
    case "RecTy": {
      let scope = w.scope;
      const fields = w.types.map((t, k) => {
        const field = { name: w.names[k] ?? "", type: readBack(g, depth + k, evaluate(g, scope, t)) };
        scope = extend(scope, variable(depth + k, UNTYPED));
        return field;
      });
      return { tag: "RecTy", fields };
    }
    case "Rec":
      return { tag: "Rec", fields: w.fields.map(([name, x]) => ({ name, value: readBack(g, depth, x) })) };
    case "Former": {
      const head: Term =
        w.kind === "data"
          ? { tag: "DataTy", sort: w.name, levels: w.levels }
          : w.kind === "record"
            ? { tag: "RecordTy", name: w.name, levels: w.levels }
            : { tag: "Elim", sort: w.name, levels: w.levels };
      return w.args.reduce<Term>((f, a) => app1(f, readBack(g, depth, a)), head);
    }
    case "Con": {
      if (w.path === undefined) return { tag: "Con", sort: w.sort, con: w.con, args: w.args.map((a) => readBack(g, depth, a)) };
      // a path constructor is its constant applied to the parameters, the fields and the dimensions
      const head: Term = { tag: "PCon", sort: w.sort, con: w.con, levels: w.path.levels };
      const args = [...w.path.params, ...w.args].map((a) => readBack(g, depth, a));
      return [...args, ...w.path.dims.map((r) => readDim(g, depth, r))].reduce<Term>(app1, head);
    }
    case "Neu":
      return readNeutral(g, depth, w);
    case "Glued":
    case "Thunk":
      throw new Error("whnf left a delayed value");
    case "I":
    case "F":
    case "I0":
    case "I1":
    case "CofTop":
    case "CofBot":
    case "Prf":
      return { tag: w.tag };
    case "CofSym":
      return { tag: "CofSym", name: w.name };
    case "CofEq": {
      const left = readDim(g, depth, w.left);
      const right = readDim(g, depth, w.right);
      // an equation between an endpoint and a variable is written variable first
      return isEndpoint(left) && !isEndpoint(right) ? { tag: "CofEq", left: right, right: left } : { tag: "CofEq", left, right };
    }
    case "CofAnd":
    case "CofOr":
      return { tag: w.tag, left: readBack(g, depth, w.left), right: readBack(g, depth, w.right) };
    case "PrfTy":
      return { tag: "PrfTy", cof: readBack(g, depth, w.cof) };
    case "Split": {
      const faces: Face[] = [];
      for (const f of w.faces) {
        for (const cl of clauses(g, g.branch, f.cof)) {
          faces.push({ cof: conjunction(g, depth, cl.atoms), body: g.withBranch(cl.branch, () => readBack(g, depth, f.body())) });
        }
      }
      return { tag: "Sys", faces };
    }
    case "ExtTy": {
      const n = w.names.length;
      const dims = Array.from({ length: n }, (_, k) => variable(depth + k, INTERVAL));
      const inner = depth + n;
      const family = readBack(g, inner, extFamily(g, w, dims));
      const faces = extFaces(g, w, dims).map((f) => ({
        cof: readBack(g, inner, f.cof),
        body: underClauses(g, inner, f.cof, () => readBack(g, inner, f.body())),
      }));
      return { tag: "Ext", names: w.names, family, faces };
    }
    case "ELam": {
      const x = fresh(INTERVAL);
      const e = ty === null ? null : whnf(g, ty);
      const bodyTy = e?.tag === "ExtTy" && e.names.length === 1 ? extFamily(g, e, [x]) : null;
      return { tag: "ExtLam", name: w.name, body: readBack(g, depth + 1, inst(g, w.body, x), bodyTy) };
    }
    case "SubTy": {
      const type = readBack(g, depth, w.type);
      const cof = readBack(g, depth, w.cof);
      return { tag: "SubTy", type, cof, term: underClauses(g, depth, w.cof, () => readBack(g, depth, w.bdry())) };
    }
    case "InS":
      return { tag: "InS", term: readBack(g, depth, w.term) };
    case "VTy":
      return { tag: "V", r: readDim(g, depth, w.r), ...readVParts(g, depth, w.r, w.a, w.b, w.e) };
    case "VIn": {
      const parts = readVParts(g, depth, w.r, w.a, w.b, w.e);
      const u = underClauses(g, depth, atZero(w.r), () => readBack(g, depth, w.u()));
      return { tag: "VIn", r: readDim(g, depth, w.r), ...parts, u, v: readBack(g, depth, w.v, w.b) };
    }
    case "Box": {
      const z = variable(depth, INTERVAL);
      const sides: BoxSide[] = [];
      for (const x of w.sides) {
        for (const cl of clauses(g, g.branch, x.cof)) {
          const [tube, side] = g.withBranch(cl.branch, () => [readBack(g, depth + 1, x.tube(z)), readBack(g, depth, x.side())] as const);
          sides.push({ cof: conjunction(g, depth, cl.atoms), name: x.name, tube, side });
        }
      }
      const r = readDim(g, depth, w.r);
      const s = readDim(g, depth, w.s);
      return { tag: "Box", r, s, type: readBack(g, depth, w.type), sides, cap: readBack(g, depth, w.cap, w.type) };
    }
  }
}

const atZero = (r: Val): Val => ({ tag: "CofEq", left: r, right: { tag: "I0" } });

/** A, B and e of a V type: A and e are read where r = 0. */
function readVParts(g: Globals, depth: number, r: Val, a: () => Val, b: Val, e: () => Val): { a: Term; b: Term; e: Term } {
  return {
    a: underClauses(g, depth, atZero(r), () => readBack(g, depth, a())),
    b: readBack(g, depth, b),
    e: underClauses(g, depth, atZero(r), () => readBack(g, depth, e())),
  };
}

/** The tubes of an hcom or a cap: each read under one more dimension, once per clause of its face. */
function readTubes(g: Globals, depth: number, tubes: readonly Tube[], type: Val | null): TubeTerm[] {
  const z = variable(depth, INTERVAL);
  const out: TubeTerm[] = [];
  for (const u of tubes) {
    for (const cl of clauses(g, g.branch, u.cof)) {
      const body = g.withBranch(cl.branch, () => readBack(g, depth + 1, u.body(z), type));
      out.push({ cof: conjunction(g, depth, cl.atoms), name: u.name, body });
    }
  }
  return out;
}

/** A Kan operation that does not compute: its line is read under one more dimension, each tube once per clause of its face. */
function readKan(g: Globals, depth: number, h: KanHead): Term {
  const r = readDim(g, depth, h.r);
  const s = readDim(g, depth, h.s);
  const z = variable(depth, INTERVAL);
  switch (h.tag) {
    case "Coe":
    case "FCoe":
      return { tag: h.tag, r, s, name: h.line.name, line: readBack(g, depth + 1, h.line.at(z)), arg: readBack(g, depth, h.arg) };
    case "TCoe":
      return {
        tag: "TCoe",
        r,
        s,
        name: h.line.name,
        line: readBack(g, depth + 1, h.line.at(z)),
        indices: h.indices.map((e) => readBack(g, depth, e)),
        arg: readBack(g, depth, h.arg),
      };
    case "HCom": {
      const tubes = readTubes(g, depth, h.tubes, h.type);
      return { tag: "HCom", r, s, type: readBack(g, depth, h.type), tubes, cap: readBack(g, depth, h.cap, h.type) };
    }
  }
}

function readNeutral(g: Globals, depth: number, w: Val & { tag: "Neu" }): Term {
  let t: Term;
  let frames: readonly Frame[] = w.spine;
  const h = w.head;
  if (h.tag === "Var") {
    t = w.spine.length === 0 ? readDim(g, depth, w) : { tag: "Var", index: depth - 1 - h.level };
  } else if (h.tag === "Const") {
    t = { tag: "Def", name: h.name, levels: h.levels };
    // a sealed constant under its `out_s` is written as the reference that abbreviates both (sealed.md)
    if (g.def(h.name)?.sealed === true && frames[0]?.tag === "OutS") frames = frames.slice(1);
  } else {
    t = readKan(g, depth, h);
  }
  for (const f of frames) {
    switch (f.tag) {
      case "App":
        t = app1(t, readBack(g, depth, f.arg));
        break;
      case "Proj":
        t = { tag: "Proj", term: t, field: f.field };
        break;
      case "Elim": {
        const head: Term = { tag: "Elim", sort: f.sort, levels: f.levels };
        t = app1(f.args.reduce<Term>((h, a) => app1(h, readBack(g, depth, a)), head), t);
        break;
      }
      case "ExtApp":
        t = { tag: "ExtApp", term: t, dims: f.dims.map((r) => readDim(g, depth, r)) };
        break;
      case "OutS":
        t = { tag: "OutS", term: t };
        break;
      case "VProj":
        t = { tag: "VProj", r: readDim(g, depth, f.r), ...readVParts(g, depth, f.r, f.a, f.b, f.e), arg: t };
        break;
      case "Cap": {
        const r = readDim(g, depth, f.r);
        const s = readDim(g, depth, f.s);
        t = { tag: "Cap", r, s, type: readBack(g, depth, f.type), tubes: readTubes(g, depth, f.tubes, null), arg: t };
        break;
      }
    }
  }
  return t;
}

export type NormalForm = { readonly ok: true; readonly text: string } | { readonly ok: false; readonly kind: string; readonly message: string };

/**
 * The normal form of an admitted definition's body, printed. A definition
 * with no body (an axiom, a sealed constant) is its own normal form: its
 * name, at its own levels.
 */
export function normalForm(kernel: Kernel, name: string): NormalForm {
  const g = kernel.globals;
  const d = g.def(name);
  if (d === undefined) return { ok: false, kind: "UnknownDefinition", message: `no definition is named ${name}` };
  if (d.body === null) {
    const levels = d.levelParams.length === 0 ? "" : ` {${d.levelParams.map(textName).join(", ")}}`;
    return { ok: true, text: textName(name) + levels };
  }
  g.steps = 0;
  g.branch = Branch.EMPTY;
  try {
    const own: Level[] = d.levelParams.map((_, k) => levelParam(k));
    const ty = evaluate(g, { env: [], levels: own }, d.type);
    const t = readBack(g, 0, defValue(g, name, own), ty);
    return { ok: true, text: printTerm(g, t, d.levelParams) };
  } catch (e) {
    if (e instanceof LimitError) return { ok: false, kind: "ResourceLimit", message: "the step limit was reached" };
    if (e instanceof RangeError) return { ok: false, kind: "ResourceLimit", message: "the normal form is nested too deeply" };
    throw e;
  }
}

// ---------------------------------------------------------------- printing

/** Whether `name` reads back as written wherever a name can stand (names.rs `is_text_name`). */
function isTextName(name: string): boolean {
  return (
    name !== "" &&
    [...name].every(isIdentChar) &&
    !isKeyword(name) &&
    // `--` starts a comment, and so does `{-a`; `b-}` ends one
    !name.startsWith("-") &&
    !name.endsWith("-") &&
    // a number reads as a level or a dimension
    !/^[0-9]+$/.test(name)
  );
}

/** How a name is written in core text: itself if it is a plain identifier, else quoted (names.rs `text_name`). */
export function textName(name: string): string {
  if (isTextName(name)) return name;
  const escaped = (c: string): boolean => c === '"' || c === "\\" || c === "\n" || isForbidden(c);
  const pieces = [...name].map((c) => (escaped(c) ? `\\u{${(c.codePointAt(0) ?? 0).toString(16)}}` : c)).join("");
  return `"${pieces}"`;
}

/** A field's name where it is declared, given or projected: a plain number stands bare (names.rs `text_label`). */
const label = (name: string): string =>
  /^[0-9]{1,9}$/.test(name) && (name === "0" || !name.startsWith("0")) ? name : textName(name);
/** max(c, α + n, …) as the text format writes it (level.rs `show_with`). */
function showLevel(l: Level, names: readonly string[]): string {
  const showConstant = l.terms.every((t) => t.offset < l.base);
  const several = (showConstant ? 1 : 0) + l.terms.length > 1;
  const parts = showConstant ? [String(l.base)] : [];
  for (const t of l.terms) {
    const a = names[t.param] !== undefined ? textName(names[t.param] ?? "") : `α${t.param}`;
    parts.push(t.offset === 0 ? a : several ? `(${a} + ${t.offset})` : `${a} + ${t.offset}`);
  }
  return parts.join(" ⊔ ");
}

/** After `Type` a level is an atom. */
const levelAtom = (s: string): string => (s.includes(" ") ? `(${s})` : s);

const wantsAPrime = (base: string): boolean => /^[0-9]+$/.test(base) || base.endsWith("◌");

/** Every way `s` reads as a base and a suffix: `x'` is x and 1, `x''` x and 2, `x7` x and 7 (print.rs `readings`). */
function readings(s: string, f: (base: string, k: number) => void): void {
  if (s.endsWith("''")) f(s.slice(0, -2), 2);
  if (s.endsWith("'")) f(s.slice(0, -1), 1);
  const digits = s.length - s.replace(/[0-9]+$/, "").length;
  for (let j = 1; j <= Math.min(digits, 20); j++) {
    const base = s.slice(0, s.length - j);
    const rest = s.slice(s.length - j);
    const k = Number(rest);
    if (!rest.startsWith("0") && k >= 3) {
      f(base, k);
      if (base.endsWith("'") && wantsAPrime(base.slice(0, -1))) f(base.slice(0, -1), k);
    }
  }
}

/** The names in scope while printing, innermost last (print.rs `Names`). */
class Names {
  readonly names: string[] = [];
  /** The positions of record labels spelled `_`: only these hide what is spelled `_`. */
  private readonly underscoreLabels = new Set<number>();

  count(name: string): number {
    return this.names.filter((n) => n === name).length;
  }

  push(name: string): void {
    this.names.push(name);
  }

  pushLabel(name: string): void {
    if (name === "_") this.underscoreLabels.add(this.names.length);
    this.push(name);
  }

  pushNew(name: string): void {
    if (this.count(name) === 0) this.push(name);
  }

  pop(n = 1): void {
    for (let k = 0; k < n; k++) {
      this.underscoreLabels.delete(this.names.length - 1);
      this.names.pop();
    }
  }

  canBeMeant(i: number): boolean {
    return this.names[i] !== "_" || this.underscoreLabels.has(i);
  }

  /** How many positions from `nearer` on hold exactly `name`. */
  heldFrom(name: string, nearer: number): number {
    let n = 0;
    for (let i = nearer; i < this.names.length; i++) {
      if (this.names[i] === name && (name !== "_" || this.underscoreLabels.has(i))) n += 1;
    }
    return n;
  }

  /** A name for a binder hinted `hint` that nothing taken uses: x, x', x'', x3, x4, … */
  fresh(hint: string): string {
    const base = hint === "" || hint === "_" ? "x" : hint;
    if (this.count(base) === 0) return base;
    let highest = 0;
    for (const n of this.names) readings(n, (b, k) => {
      if (b === base) highest = Math.max(highest, k);
    });
    const next = highest + 1;
    if (next === 1) return `${base}'`;
    if (next === 2) return `${base}''`;
    return wantsAPrime(base) ? `${base}'${next}` : `${base}${next}`;
  }
}

/** Precedence, loosest first (print.rs `Prec`). Or, And and Eqn are the cofibration connectives. */
const Prec = { Binder: 0, Times: 1, Or: 2, And: 3, Eqn: 4, App: 5, Proj: 6, Atom: 7 } as const;
type Prec = (typeof Prec)[keyof typeof Prec];

/** The largest free index of `t` plus one, under `under` binders (0 when it has none). */
function past(t: Term, under = 0): number {
  if (t.tag === "Var") return t.index >= under ? t.index - under + 1 : 0;
  return Math.max(0, ...subterms(t).map(([u, k]) => past(u, under + k)));
}

function occurs(t: Term, i: number): boolean {
  if (t.tag === "Var") return t.index === i;
  return subterms(t).some(([u, k]) => occurs(u, i + k));
}

/** A record type with at least two fields named exactly 0, 1, …: written `A × B × …`. */
const positional = (t: Term & { tag: "RecTy" }): boolean =>
  t.fields.length >= 2 && t.fields.every((f, k) => f.name === String(k));

/** The endpoints of a path type: faces exactly `i = 0 ↦ a₀ | i = 1 ↦ a₁`, neither mentioning i. */
function pathEnds(t: Term & { tag: "Ext" }): readonly [Term, Term] | null {
  if (t.names.length !== 1 || t.faces.length !== 2) return null;
  const [f0, f1] = t.faces;
  const at = (f: Face | undefined, end: "I0" | "I1"): Term | null =>
    f !== undefined && f.cof.tag === "CofEq" && f.cof.left.tag === "Var" && f.cof.left.index === 0 && f.cof.right.tag === end && !occurs(f.body, 0)
      ? f.body
      : null;
  const a0 = at(f0, "I0");
  const a1 = at(f1, "I1");
  return a0 !== null && a1 !== null ? [a0, a1] : null;
}

/** How tightly the head of an application or an `@` is written (print.rs `head_prec`). */
const headPrec = (t: Term): Prec => (t.tag === "Type" || t.tag === "Ext" ? Prec.Atom : Prec.App);

class Printer {
  private readonly g: Globals;
  private readonly levelNames: readonly string[];

  constructor(g: Globals, levelNames: readonly string[]) {
    this.g = g;
    this.levelNames = levelNames;
  }

  /** Whether another declaration has a constructor of this name: then it is written by its sort, `X.c`. */
  private shared(sort: string, con: string): boolean {
    const own = this.g.sort(sort)?.data;
    return this.g.consNamed(con).some((c) => c.data !== own);
  }

  private level(l: Level): string {
    return showLevel(l, this.levelNames);
  }

  private levelArgs(levels: readonly Level[]): string {
    return levels.length === 0 ? "" : ` {${levels.map((l) => this.level(l)).join(", ")}}`;
  }

  /** The names a binder must not take: every global the term writes and the labels that can hide something. */
  fixedNames(t: Term, to: Names): void {
    switch (t.tag) {
      case "DataTy":
      case "Elim":
        return to.pushNew(t.sort);
      case "RecordTy":
      case "Def":
        return to.pushNew(t.name);
      case "Con":
      case "PCon":
        to.pushNew(t.con);
        if (this.shared(t.sort, t.con)) to.pushNew(t.sort);
        break;
      case "RecTy": {
        const numbered = t.fields.every((f) => /^[0-9]+$/.test(f.name));
        const hides: boolean[] = t.fields.map(() => true);
        if (!numbered) {
          let later = false;
          for (let i = t.fields.length - 1; i >= 0; i--) {
            hides[i] = later;
            later ||= past(t.fields[i]?.type ?? t) > i;
          }
        }
        t.fields.forEach((f, i) => {
          if (hides[i]) to.pushNew(f.name);
          this.fixedNames(f.type, to);
        });
        return;
      }
    }
    for (const [u] of subterms(t)) this.fixedNames(u, to);
  }

  /** `name`, with a mark `name@k` when `k` names from `nearer` on hide it. */
  private marked(names: Names, nearer: number, alone: number, name: string): string {
    const k = names.count(name) > alone ? names.heldFrom(name, nearer) : 0;
    return k === 0 ? textName(name) : `${textName(name)}@${k}`;
  }

  private conName(names: Names, floor: number, sort: string, con: string): string {
    if (this.shared(sort, con)) return `${this.marked(names, floor, 1, sort)}.${textName(con)}`;
    return this.marked(names, floor, 1, con);
  }

  private prec(t: Term): Prec {
    switch (t.tag) {
      case "RecTy":
        return positional(t) ? Prec.Times : Prec.Atom;
      case "Var":
      case "Rec":
      case "Meta":
      case "I":
      case "I0":
      case "I1":
      case "F":
      case "CofTop":
      case "CofBot":
      case "Prf":
      case "PrfTy":
      case "Sys":
        return Prec.Atom;
      case "Def":
      case "DataTy":
      case "RecordTy":
      case "PCon":
        return t.levels.length === 0 ? Prec.Atom : Prec.App;
      case "Con":
        return t.args.length === 0 ? Prec.Atom : Prec.App;
      case "Proj":
        return Prec.Proj;
      case "App":
      case "The":
      case "Type":
      case "Elim":
      case "CofSym":
      case "Ext":
      case "ExtApp":
      case "SubTy":
      case "InS":
      case "OutS":
      case "Coe":
      case "FCoe":
      case "TCoe":
      case "HCom":
      case "V":
      case "VIn":
      case "VProj":
      case "Box":
      case "Cap":
        return Prec.App;
      case "CofOr":
        return Prec.Or;
      case "CofAnd":
        return Prec.And;
      case "CofEq":
        return Prec.Eqn;
      case "Lam":
      case "Let":
      case "Pi":
      case "ILam":
      case "CLam":
      case "LamP":
      case "ExtLam":
        return Prec.Binder;
    }
  }

  go(names: Names, floor: number, t: Term, ctx: Prec): string {
    const body = this.body(names, floor, t);
    return this.prec(t) < ctx ? `(${body})` : body;
  }

  private body(names: Names, floor: number, t: Term): string {
    const go = (u: Term, ctx: Prec): string => this.go(names, floor, u, ctx);
    const faces = (fs: readonly Face[]): string => `[${fs.map((f) => `${go(f.cof, Prec.Binder)} ↦ ${go(f.body, Prec.Binder)}`).join(" | ")}]`;
    switch (t.tag) {
      case "Var": {
        const k = names.names.length - 1 - t.index;
        if (k < floor) return `#${t.index}`;
        if (!names.canBeMeant(k)) return `${textName("_")}@0`;
        return this.marked(names, k + 1, 2, names.names[k] ?? "");
      }
      case "Def":
        return this.marked(names, floor, 1, t.name) + this.levelArgs(t.levels);
      case "Let": {
        const x = names.fresh(t.name);
        const head = `let ${textName(x)} : ${go(t.type, Prec.Binder)} = ${go(t.value, Prec.Binder)} in `;
        names.push(x);
        const rest = go(t.body, Prec.Binder);
        names.pop();
        return head + rest;
      }
      case "The":
        return `the ${go(t.type, Prec.Proj)} ${go(t.term, Prec.Proj)}`;
      case "Type":
        return `Type ${levelAtom(this.level(t.level))}`;
      case "Pi": {
        let head: string;
        if (!occurs(t.cod, 0)) {
          head = `${go(t.dom, Prec.App)} → `;
          names.push("_");
        } else {
          const x = names.fresh(t.name);
          head = `(${textName(x)} : ${go(t.dom, Prec.Binder)}) → `;
          names.push(x);
        }
        const rest = go(t.cod, Prec.Binder);
        names.pop();
        return head + rest;
      }
      case "Lam": {
        let out = "λ";
        let b: Term = t;
        let n = 0;
        while (b.tag === "Lam") {
          const x = names.fresh(b.name);
          out += ` ${textName(x)}`;
          names.push(x);
          b = b.body;
          n += 1;
        }
        out += `. ${go(b, Prec.Binder)}`;
        names.pop(n);
        return out;
      }
      case "ILam":
      case "CLam": {
        // λ (i : 𝕀) (α : 𝔽). body: one group for a run of binders of these two sorts
        let out = "λ";
        let b: Term = t;
        let n = 0;
        while (b.tag === "ILam" || b.tag === "CLam") {
          const x = names.fresh(b.name);
          out += ` (${textName(x)} : ${b.tag === "ILam" ? "𝕀" : "𝔽"})`;
          names.push(x);
          b = b.body;
          n += 1;
        }
        out += `. ${go(b, Prec.Binder)}`;
        names.pop(n);
        return out;
      }
      case "LamP": {
        const head = `λ [${go(t.cof, Prec.Binder)}]. `;
        names.push("*");
        const rest = go(t.body, Prec.Binder);
        names.pop();
        return head + rest;
      }
      case "App": {
        const head = t.fn.tag === "ExtApp" ? Prec.Atom : headPrec(t.fn);
        const f = go(t.fn, head);
        return `${t.fn.tag === "Con" ? `(${f})` : f} ${go(t.arg, Prec.Proj)}`;
      }
      case "RecTy": {
        if (positional(t)) {
          const parts = t.fields.map((f, k) => {
            const used = t.fields.some((later, j) => j > k && occurs(later.type, j - 1 - k));
            if (used) {
              const x = names.fresh("x");
              const s = `(${textName(x)} : ${go(f.type, Prec.Binder)})`;
              names.push(x);
              return s;
            }
            const s = go(f.type, Prec.Or);
            names.push("_");
            return s;
          });
          names.pop(t.fields.length);
          return parts.join(" × ");
        }
        const parts = t.fields.map((f) => {
          const s = `${label(f.name)} : ${go(f.type, Prec.Binder)}`;
          names.pushLabel(f.name);
          return s;
        });
        names.pop(t.fields.length);
        return `{${parts.join("; ")}}`;
      }
      case "Rec":
        return `record {${t.fields.map((f) => `${label(f.name)} = ${go(f.value, Prec.Binder)}`).join("; ")}}`;
      case "Proj": {
        const u = go(t.term, Prec.Proj);
        const bare = t.term.tag === "DataTy" && t.term.levels.length === 0;
        return `${bare ? `(${u})` : u}.${label(t.field)}`;
      }
      case "DataTy":
        return this.marked(names, floor, 1, t.sort) + this.levelArgs(t.levels);
      case "RecordTy":
        return this.marked(names, floor, 1, t.name) + this.levelArgs(t.levels);
      case "Elim":
        return `elim ${textName(t.sort)}${this.levelArgs(t.levels)}`;
      case "Con":
        return [this.conName(names, floor, t.sort, t.con), ...t.args.map((a) => go(a, Prec.Proj))].join(" ");
      case "PCon":
        return this.conName(names, floor, t.sort, t.con) + this.levelArgs(t.levels);
      case "Meta":
        return `?${t.id}`;
      // ---- the cubical forms ----
      case "I":
        return "𝕀";
      case "F":
        return "𝔽";
      case "I0":
        return "0";
      case "I1":
        return "1";
      case "CofTop":
        return "⊤";
      case "CofBot":
        return "⊥";
      case "Prf":
        return "*";
      case "CofSym":
        return `Υ ${textName(t.name)}`;
      case "CofEq":
        return `${go(t.left, Prec.Proj)} = ${go(t.right, Prec.Proj)}`;
      // both connectives parse left-nested: the left operand may be the same connective bare
      case "CofAnd":
        return `${go(t.left, Prec.And)} ∧ ${go(t.right, Prec.Eqn)}`;
      case "CofOr":
        return `${go(t.left, Prec.Or)} ∨ ${go(t.right, Prec.And)}`;
      case "PrfTy":
        return `[${go(t.cof, Prec.Binder)}]`;
      case "Sys":
        return faces(t.faces);
      case "Ext": {
        const ends = pathEnds(t);
        if (ends !== null) {
          // `Path A a₀ a₁`, or `PathP (i. A) a₀ a₁` when the family uses i; the ends are printed under the binder unchanged
          const dependent = occurs(t.family, 0);
          const x = dependent ? names.fresh(t.names[0] ?? "_") : "_";
          names.push(x);
          const family = dependent ? `PathP (${textName(x)}. ${go(t.family, Prec.Binder)})` : `Path ${go(t.family, Prec.Proj)}`;
          const out = `${family} ${go(ends[0], Prec.Proj)} ${go(ends[1], Prec.Proj)}`;
          names.pop();
          return out;
        }
        const xs = t.names.map((n) => {
          const x = names.fresh(n);
          names.push(x);
          return textName(x);
        });
        const out = `Ext (${xs.join(" ")}. ${go(t.family, Prec.Binder)}) ${faces(t.faces)}`;
        names.pop(xs.length);
        return out;
      }
      case "ExtLam": {
        const xs: string[] = [];
        let b: Term = t;
        while (b.tag === "ExtLam") {
          const x = names.fresh(b.name);
          xs.push(textName(x));
          names.push(x);
          b = b.body;
        }
        const out = `⟨${xs.join(" ")}⟩ ${go(b, Prec.Binder)}`;
        names.pop(xs.length);
        return out;
      }
      case "ExtApp":
        return `${go(t.term, headPrec(t.term))} @ ${t.dims.map((r) => go(r, Prec.Atom)).join(" ")}`;
      case "SubTy":
        return `Sub ${go(t.type, Prec.Proj)} [${go(t.cof, Prec.Binder)} ↦ ${go(t.term, Prec.Binder)}]`;
      case "InS":
        return `in_s ${go(t.term, Prec.Proj)}`;
      case "OutS":
        return `out_s ${go(t.term, Prec.Proj)}`;
      case "Coe":
      case "FCoe":
      case "TCoe": {
        const op = t.tag === "Coe" ? "coe" : t.tag === "FCoe" ? "fcoe" : "tcoe";
        const line = this.bound(names, floor, t.name, t.line);
        const indices = t.tag === "TCoe" ? ` ⟨${t.indices.map((e) => go(e, Prec.Binder)).join(", ")}⟩` : "";
        return `${op} ${go(t.r, Prec.Proj)} ${go(t.s, Prec.Proj)} (${line})${indices} ${go(t.arg, Prec.Proj)}`;
      }
      case "HCom": {
        const tubes = t.tubes.map((u) => `${go(u.cof, Prec.Binder)} ↦ ${this.bound(names, floor, u.name, u.body)}`);
        return `hcom ${go(t.r, Prec.Proj)} ${go(t.s, Prec.Proj)} ${go(t.type, Prec.Proj)} [${tubes.join(" | ")}] ${go(t.cap, Prec.Proj)}`;
      }
      case "V":
        return ["V", ...[t.r, t.a, t.b, t.e].map((u) => go(u, Prec.Proj))].join(" ");
      case "VIn":
        return ["vin", ...[t.r, t.a, t.b, t.e, t.u, t.v].map((u) => go(u, Prec.Proj))].join(" ");
      case "VProj":
        return ["vproj", ...[t.r, t.a, t.b, t.e, t.arg].map((u) => go(u, Prec.Proj))].join(" ");
      case "Box": {
        const sides = t.sides.map((x) => `${go(x.cof, Prec.Binder)} ↦ (${this.bound(names, floor, x.name, x.tube)}) ${go(x.side, Prec.Proj)}`);
        return `box ${go(t.r, Prec.Proj)} ${go(t.s, Prec.Proj)} ${go(t.type, Prec.Proj)} [${sides.join(" | ")}] ${go(t.cap, Prec.Proj)}`;
      }
      case "Cap": {
        const tubes = t.tubes.map((u) => `${go(u.cof, Prec.Binder)} ↦ ${this.bound(names, floor, u.name, u.body)}`);
        return `cap ${go(t.r, Prec.Proj)} ${go(t.s, Prec.Proj)} ${go(t.type, Prec.Proj)} [${tubes.join(" | ")}] ${go(t.arg, Prec.Proj)}`;
      }
    }
  }

  /** `x. body`, a body under one binder hinted `hint`. */
  private bound(names: Names, floor: number, hint: string, body: Term): string {
    const x = names.fresh(hint);
    names.push(x);
    const out = `${textName(x)}. ${this.go(names, floor, body, Prec.Binder)}`;
    names.pop();
    return out;
  }
}

/** `t`, a closed term, written in the core text format; its level parameters are named `levelNames`. */
export function printTerm(g: Globals, t: Term, levelNames: readonly string[] = []): string {
  const p = new Printer(g, levelNames);
  const names = new Names();
  for (const l of levelNames) names.push(l);
  p.fixedNames(t, names);
  return p.go(names, names.names.length, t, Prec.Binder);
}

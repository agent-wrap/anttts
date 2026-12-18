/**
 * Scope checking (antt-text scope.rs): named syntax to kernel terms. Resolves
 * local binders to de Bruijn indices, level parameter names to positions, and
 * other names to the items declared earlier in the text or already installed
 * in the kernel. Untrusted: the kernel walks every term again.
 */

import type { Globals } from "../kernel/globals.ts";
import { levelConst, levelEq, levelMax, levelParam, levelSucc, type Level } from "../kernel/level.ts";
import { shift, type Face, type Term, type TypedName } from "../kernel/term.ts";
import { ReadError, type Span } from "./lexer.ts";
import type { Face as RawFace, Raw, RawLevel } from "./raw.ts";

/** The names bound around the term being resolved, innermost last. */
class Locals {
  /** `null`: an anonymous binder `_`, which no name reaches. */
  private readonly names: (string | null)[] = [];
  /** The depths at which each name is bound, innermost last. */
  private readonly index = new Map<string, number[]>();

  get length(): number {
    return this.names.length;
  }

  push(x: string): void {
    if (x === "_") this.names.push(null);
    else this.pushLabel(x);
  }

  /** A record-type label, a record field or a sort marker: it binds whatever its spelling, `_` too. */
  pushLabel(x: string): void {
    const depths = this.index.get(x) ?? [];
    depths.push(this.names.length);
    this.index.set(x, depths);
    this.names.push(x);
  }

  pop(): void {
    const x = this.names.pop();
    if (x === undefined || x === null) return;
    const depths = this.index.get(x);
    depths?.pop();
    if (depths?.length === 0) this.index.delete(x);
  }

  truncate(depth: number): void {
    while (this.names.length > depth) this.pop();
  }

  /**
   * The binding of `x` after `past` nearer ones, as a de Bruijn index; or,
   * when the locals have fewer, how many more are to be passed over outside them.
   */
  indexOf(x: string, past: number): { ok: true; index: number } | { ok: false; left: number } {
    const depths = this.index.get(x) ?? [];
    const k = depths.length - 1 - past;
    const depth = depths[k];
    if (depth !== undefined) return { ok: true, index: this.names.length - 1 - depth };
    return { ok: false, left: past - depths.length };
  }
}

/** A name as a message states it, with its mark if it has one. */
const stated = (x: string, past: number): string => (past === 0 ? x : `${x}@${past}`);

/** One constructor as name resolution knows it. */
export interface KnownCon {
  readonly name: string;
  /** The number of fields `c t̄` applies it to. */
  readonly arity: number;
  /** Its dimensions: a path constructor has some, and is a constant applied like a function. */
  readonly dims: number;
  /** The sort it builds, by name and by its place in the declaration. */
  readonly sortName: string;
  readonly sortIndex: number;
  /** The declaration's first sort: how messages name the declaration. */
  readonly declName: string;
}

const qualified = (k: KnownCon): string => `${k.sortName}.${k.name}`;

export type DeclaredName = "def" | "sort" | "record";

/** The names this load has declared so far, in text order (prepared, not yet checked). */
export class Declared {
  private readonly names = new Map<string, DeclaredName>();
  /** Several when constructors of different declarations share a name. */
  private readonly cons = new Map<string, KnownCon[]>();
  /** The declaration (by its first sort) of each declared sort. */
  private readonly sortOwners = new Map<string, string>();

  get(x: string): DeclaredName | undefined {
    return this.names.get(x);
  }
  contains(x: string): boolean {
    return this.names.has(x) || this.cons.has(x);
  }
  insert(x: string, d: DeclaredName): void {
    this.names.set(x, d);
  }
  insertSort(x: string, declName: string): void {
    this.names.set(x, "sort");
    this.sortOwners.set(x, declName);
  }
  sortOwner(x: string): string | undefined {
    return this.sortOwners.get(x);
  }
  insertCon(x: string, con: KnownCon): void {
    const list = this.cons.get(x) ?? [];
    list.push(con);
    this.cons.set(x, list);
  }
  consNamed(x: string): readonly KnownCon[] {
    return this.cons.get(x) ?? [];
  }
}

/** What names resolve against: this load's declared items first, then the kernel's installed ones. */
export class NameEnv {
  readonly globals: Globals;
  readonly declared: Declared;
  constructor(globals: Globals, declared: Declared) {
    this.globals = globals;
    this.declared = declared;
  }

  lookupDef(x: string): boolean {
    const d = this.declared.get(x);
    if (d !== undefined) return d === "def";
    return this.globals.def(x) !== undefined || this.globals.symbol(x) !== undefined;
  }

  /** Whether `Prim.x` is a built-in: Fiber, IsContr and Equiv. */
  lookupBuiltin(x: string): boolean {
    return x === "Fiber" || x === "IsContr" || x === "Equiv";
  }

  lookupData(x: string): "sort" | "record" | undefined {
    const d = this.declared.get(x);
    if (d !== undefined) return d === "def" ? undefined : d;
    if (this.globals.sort(x) !== undefined) return "sort";
    if (this.globals.record(x) !== undefined) return "record";
    return undefined;
  }

  /** Every constructor named `x`: this load's, then the installed ones. */
  consNamed(x: string): KnownCon[] {
    const out = [...this.declared.consNamed(x)];
    for (const { data, decl } of this.globals.consNamed(x)) {
      const sort = data.sorts[decl.sort];
      if (sort === undefined) continue;
      out.push({ name: decl.name, arity: decl.fields.length, dims: decl.dims.length, sortName: sort.name, sortIndex: decl.sort, declName: data.name });
    }
    return out;
  }

  /** The declaration, by its first sort, that declares sort `s`. */
  sortDecl(s: string): string | undefined {
    return this.declared.sortOwner(s) ?? this.globals.sort(s)?.data.name;
  }

  /** Sort `s`'s constructor named `x`: what `X.x` denotes. */
  conOfSort(s: string, x: string): KnownCon | undefined {
    return this.consNamed(x).find((k) => k.sortName === s);
  }

  /** What a new definition, sort or record may not be named. */
  taken(x: string): boolean {
    return this.declared.contains(x) || this.globals.taken(x);
  }

  /** What a new constructor may not be named. */
  takenForCon(x: string): boolean {
    return this.declared.get(x) !== undefined || this.globals.takenByItem(x);
  }
}

/** The constructors of a data declaration still being read, by name. */
export type ProvisionalCons = Map<string, KnownCon>;

/** Universe levels above this are refused (`Level::LIMIT`). */
const LEVEL_LIMIT = 2 ** 62;

export const scopeError = (kind: string, span: Span, message: string): ReadError => new ReadError(kind, message, span.start);

export interface ScopeOptions {
  /** Locals bound before anything else, outermost first (a `_` binds nothing). */
  readonly locals?: readonly string[];
  /** Record fields bound inside the locals; they bind whatever their spelling. */
  readonly fields?: readonly string[];
  /** The sorts of the data declaration being read, bound outermost, then its parameters. */
  readonly sortMarkers?: { readonly names: readonly string[]; readonly params: readonly string[] };
  readonly provisional?: ProvisionalCons;
  /** The most terms the second and later readings of grouped domains may resolve. */
  readonly maxSteps?: number;
}

export class Scope {
  private readonly env: NameEnv;
  private readonly levelParams: readonly string[];
  private readonly locals = new Locals();
  private readonly sortMarkers: readonly string[];
  private readonly provisional: ProvisionalCons | null;
  private readonly maxSteps: number;
  private nextMeta = 0;
  /** Terms resolved so far, and those of finished re-readings of grouped domains. */
  private count = 0;
  private readAgain = 0;
  private againFrom: { from: number; span: Span } | null = null;

  constructor(env: NameEnv, levelParams: readonly string[], options: ScopeOptions = {}) {
    this.env = env;
    this.levelParams = levelParams;
    this.provisional = options.provisional ?? null;
    this.maxSteps = options.maxSteps ?? 50_000_000;
    this.sortMarkers = options.sortMarkers?.names ?? [];
    for (const s of this.sortMarkers) this.locals.pushLabel(s);
    for (const p of options.sortMarkers?.params ?? []) this.locals.push(p);
    for (const x of options.locals ?? []) this.locals.push(x);
    for (const f of options.fields ?? []) this.locals.pushLabel(f);
  }

  term(r: Raw): Term {
    this.count += 1;
    return r.r === "App" ? this.app(r) : this.termInner(r);
  }

  private termInner(r: Raw): Term {
    switch (r.r) {
      case "Var":
        return this.resolve(r.name, r.past, r.span, []);
      case "Inst":
        return this.inst(r.name, r.past, r.levels, r.span);
      case "Type":
        return { tag: "Type", level: this.level(r.level) };
      case "Pi": {
        const dom = this.term(r.dom);
        const cod = this.under(r.name, () => this.term(r.cod));
        return { tag: "Pi", name: r.name, dom, cod };
      }
      case "Pis": {
        const doms = this.groupDomains(r.names.length, r.dom);
        let t = this.underAll(r.names, () => this.term(r.cod));
        for (let k = r.names.length - 1; k >= 0; k--) {
          t = { tag: "Pi", name: r.names[k] ?? "_", dom: doms[k] ?? t, cod: t };
        }
        return t;
      }
      case "Lam": {
        const body = this.under(r.name, () => this.term(r.body));
        const tag = r.sort === "Term" ? "Lam" : r.sort === "Interval" ? "ILam" : "CLam";
        return { tag, name: r.name, body };
      }
      case "App":
        return this.app(r);
      case "Let": {
        const type = this.term(r.type);
        const value = this.term(r.value);
        const body = this.under(r.name, () => this.term(r.body));
        return { tag: "Let", name: r.name, type, value, body };
      }
      case "The": {
        const type = this.term(r.type);
        return { tag: "The", type, term: this.term(r.term) };
      }
      case "RecTy":
        return this.recTy(r.fields.map(([f, a]) => [f, f, a] as const), true);
      case "Sigma":
        return this.recTy(r.comps.map(([x, a], k) => [String(k), x, a] as const), false);
      case "Rec":
        return { tag: "Rec", fields: r.fields.map(([name, t]) => ({ name, value: this.term(t) })) };
      case "Proj":
        return this.dottedName(r.term, r.field, r.levels, r.span) ?? { tag: "Proj", term: this.term(r.term), field: r.field };
      case "Paren":
        return this.term(r.term);
      case "Hole":
        return { tag: "Meta", id: this.nextMeta++ };
      case "Lit": {
        const name = r.text.split(" ")[0] ?? r.text;
        throw scopeError("UnboundName", r.span, `no literals of \`${name}\` are read here: this reader reads none`);
      }
      case "Elim": {
        if (this.env.lookupData(r.sort) !== "sort") {
          throw scopeError("UnboundName", r.span, `\`elim ${r.sort}\`: \`${r.sort}\` is not a data type's sort`);
        }
        return { tag: "Elim", sort: r.sort, levels: r.levels.map((l) => this.level(l)) };
      }
      // ---- the cubical forms ----
      case "I":
        return { tag: "I" };
      case "I0":
        return { tag: "I0" };
      case "I1":
        return { tag: "I1" };
      case "CofTy":
        return { tag: "F" };
      case "CofTop":
        return { tag: "CofTop" };
      case "CofBot":
        return { tag: "CofBot" };
      case "CofSym":
        if (!this.env.lookupDef(r.name)) {
          throw scopeError("UnboundName", r.nameSpan, `\`Υ ${r.name}\`: no definition named \`${r.name}\` comes before this point`);
        }
        return { tag: "CofSym", name: r.name };
      case "Star":
        return { tag: "Prf" };
      case "CofEq":
      case "CofAnd":
      case "CofOr": {
        const left = this.term(r.left);
        return { tag: r.r, left, right: this.term(r.right) };
      }
      case "PrfTy":
        return { tag: "PrfTy", cof: this.term(r.cof) };
      case "LamP": {
        // the proof is spelled `"*"` as a variable; `*` itself reads as the proof term
        const cof = this.term(r.cof);
        return { tag: "LamP", cof, body: this.under("*", () => this.term(r.body)) };
      }
      case "Ext":
        return this.underAll(r.names, () => {
          const family = this.term(r.family);
          return { tag: "Ext", names: r.names, family, faces: this.faces(r.faces) };
        });
      case "PathP": {
        // the endpoints are written outside the binder, and weakened under it
        const family = this.under(r.name, () => this.term(r.family));
        const a0 = shift(this.term(r.left), 1);
        const a1 = shift(this.term(r.right), 1);
        const i: Term = { tag: "Var", index: 0 };
        const faces: Face[] = [
          { cof: { tag: "CofEq", left: i, right: { tag: "I0" } }, body: a0 },
          { cof: { tag: "CofEq", left: i, right: { tag: "I1" } }, body: a1 },
        ];
        return { tag: "Ext", names: [r.name], family, faces };
      }
      case "PLam":
        return { tag: "ExtLam", name: r.name, body: this.under(r.name, () => this.term(r.body)) };
      case "ExtApp": {
        const term = this.term(r.term);
        return { tag: "ExtApp", term, dims: r.dims.map((d) => this.term(d)) };
      }
      case "SubTy": {
        const type = this.term(r.type);
        const cof = this.term(r.cof);
        return { tag: "SubTy", type, cof, term: this.term(r.term) };
      }
      case "InS":
        return { tag: "InS", term: this.term(r.term) };
      case "OutS":
        return { tag: "OutS", term: this.term(r.term) };
      case "Sys":
        return { tag: "Sys", faces: this.faces(r.faces) };
      case "Coe":
      case "FCoe": {
        const s = this.term(r.from);
        const t = this.term(r.to);
        const line = this.under(r.name, () => this.term(r.line));
        return { tag: r.r, r: s, s: t, name: r.name, line, arg: this.term(r.term) };
      }
      case "TCoe": {
        const s = this.term(r.from);
        const t = this.term(r.to);
        const line = this.under(r.name, () => this.term(r.line));
        const indices = r.indices.map((e) => this.term(e));
        return { tag: "TCoe", r: s, s: t, name: r.name, line, indices, arg: this.term(r.term) };
      }
      case "HCom": {
        const s = this.term(r.from);
        const t = this.term(r.to);
        const type = this.term(r.type);
        const tubes = r.tubes.map((f) => {
          const cof = this.term(f.cof);
          return { cof, name: f.body.name, body: this.under(f.body.name, () => this.term(f.body.body)) };
        });
        return { tag: "HCom", r: s, s: t, type, tubes, cap: this.term(r.cap) };
      }
      case "V":
      case "VIn":
      case "VProj": {
        const p = r.parts.map((x) => this.term(x));
        const [rr, a, b, e, x, y] = p;
        const want = r.r === "V" ? 4 : r.r === "VIn" ? 6 : 5;
        if (p.length !== want || rr === undefined || a === undefined || b === undefined || e === undefined) {
          return this.notYet(r.span, `this ${r.r} with ${p.length} parts`);
        }
        if (r.r === "V") return { tag: "V", r: rr, a, b, e };
        if (r.r === "VProj" && x !== undefined) return { tag: "VProj", r: rr, a, b, e, arg: x };
        if (r.r === "VIn" && x !== undefined && y !== undefined) return { tag: "VIn", r: rr, a, b, e, u: x, v: y };
        return this.notYet(r.span, `this ${r.r}`);
      }
      case "Box": {
        const s = this.term(r.from);
        const t = this.term(r.to);
        const type = this.term(r.type);
        const sides = r.sides.map((f) => {
          const cof = this.term(f.cof);
          const tube = this.under(f.body.name, () => this.term(f.body.tube));
          return { cof, name: f.body.name, tube, side: this.term(f.body.side) };
        });
        return { tag: "Box", r: s, s: t, type, sides, cap: this.term(r.cap) };
      }
      case "Cap": {
        const s = this.term(r.from);
        const t = this.term(r.to);
        const type = this.term(r.type);
        const tubes = r.tubes.map((f) => {
          const cof = this.term(f.cof);
          return { cof, name: f.body.name, body: this.under(f.body.name, () => this.term(f.body.body)) };
        });
        return { tag: "Cap", r: s, s: t, type, tubes, arg: this.term(r.term) };
      }
    }
  }

  private faces(fs: readonly RawFace<Raw>[]): Face[] {
    return fs.map((f) => {
      const cof = this.term(f.cof);
      return { cof, body: this.term(f.body) };
    });
  }

  private notYet(span: Span, what: string): never {
    throw scopeError("NotYetSupported", span, `${what} is not supported by this kernel yet`);
  }

  /** An application; `c t₁ … tₙ` with `c` a point constructor becomes one node. */
  private app(r: Raw): Term {
    const spine: Raw[] = [];
    let head = r;
    while (head.r === "App") {
      spine.unshift(head.arg);
      head = head.fn;
    }
    const con = this.pointConstructor(head);
    if (con !== null && con.k.dims === 0) {
      const args = spine.map((u) => this.term(u));
      return this.conTerm(con.k, con.written, con.span, con.levels, args);
    }
    let f = this.term(head);
    for (const u of spine) f = { tag: "App", fn: f, arg: this.term(u) };
    return f;
  }

  /** The point constructor that `head` names: bare, with (refused) level arguments, or by its sort, `X.c`. */
  private pointConstructor(head: Raw): { k: KnownCon; written: string; span: Span; levels: Level[] } | null {
    if ((head.r === "Var" || head.r === "Inst") && this.pastTheLocals(head.name, head.past) && !this.env.lookupDef(head.name)) {
      const k = this.conRef(head.name, head.span);
      if (k === undefined) return null;
      const levels = head.r === "Inst" ? head.levels.map((l) => this.level(l)) : [];
      return { k, written: stated(head.name, head.past), span: head.span, levels };
    }
    if (head.r === "Proj" && head.term.r === "Var") {
      const x = head.term;
      const k = this.qualifiedCon(x.name, x.past, head.field, head.span);
      if (k === null) return null;
      const levels = head.levels.map((l) => this.level(l));
      return { k, written: `${stated(x.name, x.past)}.${head.field}`, span: head.span, levels };
    }
    return null;
  }

  /** The constructor a bare name denotes, or `undefined`; ambiguous when constructors of several sorts bear it. */
  private conRef(x: string, span: Span): KnownCon | undefined {
    const candidates = this.conCandidates(x);
    if (candidates.length <= 1) return candidates[0];
    const spellings = candidates.map((k) => `\`${qualified(k)}\``).join(" or ");
    throw scopeError("AmbiguousName", span, `\`${x}\` names constructors of several data types here: write it by its sort, ${spellings}`);
  }

  /** Every constructor named `x` in view: the declaration being read's, this load's, the installed ones. */
  private conCandidates(x: string): KnownCon[] {
    const own = this.provisional?.get(x);
    return [...(own === undefined ? [] : [own]), ...this.env.consNamed(x)];
  }

  /**
   * `x.c` read as a constructor written by its sort: `null` when `x` names no
   * sort here (the text is then a projection); otherwise sort `x`'s
   * constructor `c`, or the error that it has none.
   */
  private qualifiedCon(x: string, past: number, c: string, span: Span): KnownCon | null {
    const noSuch = (what: string): never => {
      throw scopeError("UnboundName", span, what);
    };
    const head = stated(x, past);
    const found = this.locals.indexOf(x, past);
    if (found.ok) {
      const level = this.locals.length - 1 - found.index;
      if (level >= this.sortMarkers.length) return null;
      const k = this.provisional?.get(c);
      if (k === undefined) return noSuch(`\`${head}.${c}\`: no constructor \`${c}\` of sort \`${head}\` is declared before this point`);
      if (k.sortIndex !== level) return noSuch(`\`${head}.${c}\`: \`${c}\` constructs \`${k.sortName}\`, not \`${head}\`; it is written \`${qualified(k)}\``);
      return k;
    }
    if (found.left !== 0 || this.env.lookupDef(x)) return null;
    if (this.env.lookupData(x) !== "sort") return null;
    const k = this.env.conOfSort(x, c);
    if (k !== undefined) return k;
    const decl = this.env.sortDecl(x);
    const other = this.env.consNamed(c).find((o) => o.declName === decl);
    if (other !== undefined) return noSuch(`\`${head}.${c}\`: \`${c}\` constructs \`${other.sortName}\`, not \`${head}\`; it is written \`${qualified(other)}\``);
    return noSuch(`\`${head}.${c}\`: sort \`${head}\` has no constructor \`${c}\``);
  }

  /**
   * A point constructor applied to exactly its fields; the type supplies the
   * parameters and levels (R3). A path constructor is the constant `c{ℓ̄}`.
   */
  private conTerm(k: KnownCon, written: string, span: Span, levels: readonly Level[], args: readonly Term[]): Term {
    if (k.dims !== 0) return args.reduce<Term>((fn, arg) => ({ tag: "App", fn, arg }), { tag: "PCon", sort: k.sortName, con: k.name, levels });
    if (levels.length !== 0) {
      throw scopeError("Parse", span, `the constructor \`${written}\` takes no level arguments (its type supplies them)`);
    }
    if (args.length !== k.arity) {
      throw scopeError(
        "Parse",
        span,
        `the constructor \`${written}\` must be applied to exactly its ${k.arity} field(s), found ${args.length}; write \`λ\`s for a partial application`,
      );
    }
    return { tag: "Con", sort: k.sortName, con: k.name, args };
  }

  /** `x {ℓ̄}`, with x's mark. */
  private inst(x: string, past: number, levels: readonly RawLevel[], span: Span): Term {
    const found = this.locals.indexOf(x, past);
    if (this.sortMarkers.includes(x) && found.ok && found.index >= this.locals.length - this.sortMarkers.length) {
      // inside its own declaration a sort is used only at the declaration's own level parameters
      let own = levels.length === this.levelParams.length;
      levels.forEach((l, k) => {
        own = levelEq(this.level(l), levelParam(k)) && own;
      });
      if (own) return { tag: "Var", index: found.index };
      throw scopeError(
        "InvalidSignature",
        span,
        `inside its own declaration \`${stated(x, past)}\` can be used only at the declaration's own level parameters: write \`${stated(x, past)}\`, without level arguments`,
      );
    }
    if (found.ok) throw scopeError("Parse", span, `\`${stated(x, past)}\` is a local variable and takes no level arguments`);
    return this.resolve(x, past, span, levels.map((l) => this.level(l)));
  }

  /** What `t.f` is if it is no projection: `Prim.X`, or `X.c`. */
  private dottedName(t: Raw, f: string, levels: readonly RawLevel[], span: Span): Term | null {
    if (
      t.r === "Var" &&
      t.past === 0 &&
      t.name === "Prim" &&
      !this.locals.indexOf("Prim", 0).ok &&
      !this.env.lookupDef("Prim") &&
      this.env.lookupData("Prim") === undefined &&
      this.conCandidates("Prim").length === 0
    ) {
      if (!this.env.lookupBuiltin(f)) throw scopeError("UnboundName", span, `\`Prim.${f}\`: the built-in module \`Prim\` has no \`${f}\` in this kernel`);
      return { tag: "Def", name: `Prim.${f}`, levels: levels.map((l) => this.level(l)) };
    }
    if (t.r === "Var") {
      const k = this.qualifiedCon(t.name, t.past, f, span);
      if (k !== null) return this.conTerm(k, `${stated(t.name, t.past)}.${f}`, span, levels.map((l) => this.level(l)), []);
    }
    if (levels.length !== 0) {
      throw scopeError("Parse", span, `\`.${f} {…}\`: a projection takes no level arguments (only a name does)`);
    }
    return null;
  }

  /**
   * The domains of `(x₁ … xₙ : A) → B`: binder k's is A under k−1 ANONYMOUS
   * placeholders (weakening), never with the xᵢ visible. Nested groups
   * multiply these readings, so they count against the step limit.
   */
  private groupDomains(n: number, a: Raw): Term[] {
    const depth = this.locals.length;
    const outermost = this.againFrom === null;
    const doms: Term[] = [];
    try {
      for (let k = 0; k < n; k++) {
        if (outermost && k === 1) this.againFrom = { from: this.count, span: a.span };
        doms.push(this.term(a));
        this.locals.push("_");
        const again = this.againFrom;
        if (again !== null && this.readAgain + this.count - again.from > this.maxSteps) {
          throw scopeError(
            "ResourceLimit",
            again.span,
            "the type in a group `(x y : A)` is read once for each name, which multiplies where groups nest: give each nested type a definition of its own",
          );
        }
      }
    } finally {
      if (outermost && this.againFrom !== null) {
        this.readAgain += this.count - this.againFrom.from;
        this.againFrom = null;
      }
      this.locals.truncate(depth);
    }
    return doms;
  }

  /** A record type: (label, the name later field types use, type). */
  private recTy(fields: readonly (readonly [string, string, Raw])[], byTheirLabels: boolean): Term {
    const depth = this.locals.length;
    const out: TypedName[] = [];
    try {
      for (const [label, x, a] of fields) {
        out.push({ name: label, type: this.term(a) });
        if (byTheirLabels) this.locals.pushLabel(x);
        else this.locals.push(x);
      }
    } finally {
      this.locals.truncate(depth);
    }
    return { tag: "RecTy", fields: out };
  }

  private underAll<T>(xs: readonly string[], f: () => T): T {
    const depth = this.locals.length;
    for (const x of xs) this.locals.push(x);
    try {
      return f();
    } finally {
      this.locals.truncate(depth);
    }
  }

  private under<T>(x: string, f: () => T): T {
    return this.underAll([x], f);
  }

  /** Whether `x@past` means what a bare `x` would mean with no local of that spelling. */
  private pastTheLocals(x: string, past: number): boolean {
    const found = this.locals.indexOf(x, past);
    return !found.ok && found.left === 0;
  }

  /**
   * What `x` means after `past` nearer bindings of its spelling are passed
   * over: the locals, innermost first; then the top-level item of the name;
   * then the built-in `Prim.x`.
   */
  private resolve(x: string, past: number, span: Span, levels: readonly Level[]): Term {
    const found = this.locals.indexOf(x, past);
    if (levels.length === 0 && found.ok) return { tag: "Var", index: found.index };
    const left = found.ok ? 0 : found.left;
    if (left === 0) {
      if (this.env.lookupDef(x)) return { tag: "Def", name: x, levels };
      const k = this.conRef(x, span);
      if (k !== undefined) return this.conTerm(k, stated(x, past), span, levels, []);
      const data = this.env.lookupData(x);
      if (data === "sort") return { tag: "DataTy", sort: x, levels };
      if (data === "record") return { tag: "RecordTy", name: x, levels };
    }
    const item = (): boolean => this.env.lookupDef(x) || this.env.lookupData(x) !== undefined || this.conCandidates(x).length !== 0;
    if ((left === 0 || (left === 1 && item())) && this.env.lookupBuiltin(x)) {
      return { tag: "Def", name: `Prim.${x}`, levels };
    }
    const hint = this.levelParams.includes(x) ? " (it is a level parameter, usable only inside `Type …` or `{…}` level arguments)" : "";
    const message =
      past === 0
        ? `\`${x}\` is not in scope: not a local variable, nor a definition admitted earlier${hint}`
        : `\`${x}@${past}\` is not in scope: the mark passes over more bindings of \`${x}\` than there are here`;
    throw scopeError("UnboundName", span, message);
  }

  level(l: RawLevel): Level {
    switch (l.r) {
      case "Num":
        return levelConst(l.n);
      case "Var": {
        const i = this.levelParams.indexOf(l.name);
        if (i < 0) throw scopeError("UnboundName", l.span, `\`${l.name}\` is not a level parameter of this definition`);
        return levelParam(i);
      }
      case "Plus": {
        const out = levelSucc(this.level(l.level), l.n);
        if (out.base > LEVEL_LIMIT) throw scopeError("Parse", l.span, "a universe level this large is not supported");
        return out;
      }
      case "Max":
        return levelMax(this.level(l.left), this.level(l.right));
    }
  }
}

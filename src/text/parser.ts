/**
 * The parser of the core text format (antt-text parser.rs): one clause at a
 * time, from the tokens of its block. Untrusted.
 */

import { describe, lex, parseError, ReadError, type Span, type Tok } from "./lexer.ts";
import type { BinderSort, Clause, DataClause, Face, Named, Raw, RawLevel } from "./raw.ts";

/** Line starts of a text, for line and column (in characters) of an offset. */
export class LineMap {
  private readonly starts: number[] = [0];
  private readonly src: string;
  constructor(src: string) {
    this.src = src;
    for (let i = 0; i < src.length; i++) if (src[i] === "\n") this.starts.push(i + 1);
  }
  line(off: number): number {
    let lo = 0;
    let hi = this.starts.length - 1;
    while (lo < hi) {
      const mid = (lo + hi + 1) >> 1;
      if ((this.starts[mid] ?? 0) <= off) lo = mid;
      else hi = mid - 1;
    }
    return lo;
  }
  col(off: number): number {
    const start = this.starts[this.line(off)] ?? 0;
    return [...this.src.slice(start, off)].length;
  }
}

const MAX_DEPTH = 2000;

export class Parser {
  private pos = 0;
  /** Inside a `let`'s type `=` ends the type rather than forming an equation. */
  private noEq = false;
  private depth = 0;

  private readonly lines: LineMap;
  private readonly toks: [Tok, Span][];
  private readonly end: number;

  private constructor(lines: LineMap, toks: [Tok, Span][], end: number) {
    this.lines = lines;
    this.toks = toks;
    this.end = end;
  }

  /** Parses the clause in `src[start, end)`. */
  static clause(src: string, lines: LineMap, start: number, end: number): Clause {
    const p = new Parser(lines, lex(src, start, end), end);
    const c = p.parseClause();
    const rest = p.toks[p.pos];
    if (rest !== undefined) {
      throw parseError(rest[1].start, `unexpected ${describe(rest[0])} after the end of the clause`);
    }
    return c;
  }

  private here(): number {
    return this.toks[this.pos]?.[1].start ?? this.end;
  }
  private peek(k = 0): Tok | undefined {
    return this.toks[this.pos + k]?.[0];
  }
  private is(t: string, k = 0): boolean {
    return this.peek(k)?.t === t;
  }
  private next(): [Tok, Span] | undefined {
    const t = this.toks[this.pos];
    if (t !== undefined) this.pos += 1;
    return t;
  }
  private eat(t: string): boolean {
    if (this.is(t)) {
      this.pos += 1;
      return true;
    }
    return false;
  }
  private prevEnd(): number {
    return this.toks[this.pos - 1]?.[1].end ?? this.end;
  }
  private expect(t: string, context: string): Span {
    const n = this.next();
    if (n === undefined) throw parseError(this.end, `expected \`${t}\` ${context}, found the end of the declaration`);
    if (n[0].t !== t) throw parseError(n[1].start, `expected \`${t}\` ${context}, found ${describe(n[0])}`);
    return n[1];
  }
  private name(context: string): Named {
    const n = this.next();
    if (n === undefined) throw parseError(this.end, `expected a name ${context}, found the end of the declaration`);
    if (n[0].t !== "Ident") throw parseError(n[1].start, `expected a name ${context}, found ${describe(n[0])}`);
    return { name: n[0].name, span: n[1] };
  }
  private deeper<T>(f: () => T): T {
    this.depth += 1;
    if (this.depth > MAX_DEPTH) {
      throw new ReadError("ResourceLimit", "deep nesting: this term is nested deeper than the reader can follow", this.here());
    }
    try {
      return f();
    } finally {
      this.depth -= 1;
    }
  }

  private parseClause(): Clause {
    const start = this.here();
    const first = this.peek();
    if (first?.t === "Reserved" && first.word === "data") {
      this.pos += 1;
      return { c: "Data", data: this.dataClause(start, "data") };
    }
    if (this.is("record") && this.is("Ident", 1)) {
      this.pos += 1;
      return { c: "Record", data: this.dataClause(start, "record") };
    }
    if (this.eat("symbol")) {
      const n = this.name("after `symbol`");
      const p = this.peek();
      const bounded = p?.t === "Ident" && p.name === "≤";
      if (bounded) this.pos += 1;
      return { c: "Symbol", name: n.name, nameSpan: n.span, bound: bounded ? this.term() : null };
    }
    const sealed = this.eat("sealed");
    const axiom = !sealed && this.eat("axiom");
    const n = this.name("starting a declaration");
    if (!sealed && !axiom && this.eat("=")) {
      const body = this.term();
      return { c: "Def", name: n.name, body, span: { start, end: this.here() } };
    }
    const levelParams = this.levelParams(start);
    const forms = sealed
      ? `after \`sealed ${n.name}\`: a sealed constant is \`sealed ${n.name} : type\``
      : axiom
        ? `after \`axiom ${n.name}\`: an axiom is \`axiom ${n.name} : type\``
        : `after \`${n.name}\`: a declaration is \`${n.name} : type\` or \`${n.name} = term\``;
    this.expect(":", forms);
    const type = this.term();
    if (sealed) return { c: "Sealed", name: n.name, nameSpan: n.span, levelParams, type };
    if (axiom) return { c: "Axiom", name: n.name, nameSpan: n.span, levelParams, type };
    return { c: "Sig", name: n.name, levelParams, type, span: { start, end: this.here() } };
  }

  private levelParams(start: number): string[] {
    const params: string[] = [];
    if (this.eat("{")) {
      while (this.is("Ident")) params.push(this.name("as a level parameter").name);
      this.expect("}", "closing the level parameters");
      if (params.length === 0) throw parseError(this.here(), "empty level-parameter list; omit the braces");
      params.forEach((p, i) => {
        if (params.slice(0, i).includes(p)) throw parseError(start, `the level parameter \`${p}\` is declared twice`);
      });
    }
    return params;
  }

  private dataClause(start: number, kw: string): DataClause {
    const names: Named[] = [this.name(`after \`${kw}\``)];
    while (kw === "data" && this.eat("|")) names.push(this.name("after `|` (another sort of the same declaration)"));
    const shared = names.length > 1;
    const levelParams = this.levelParams(start);
    const params: [string, Raw][] = [];
    while (this.isPiBinder()) {
      this.pos += 1;
      const xs: string[] = [];
      while (this.is("Ident")) xs.push(this.name("as a parameter").name);
      this.expect(":", "in a parameter binder `(x : A)`");
      const a = this.term();
      this.expect(")", "closing a parameter binder");
      if (xs.length > 1) throw parseError(this.here(), "group each data parameter separately: `(x : A) (y : A)`");
      const x = xs[0];
      if (x !== undefined) params.push([x, a]);
    }
    const joined = (): string => names.map((n) => n.name).join(" | ");
    this.expect(":", `after the parameters of \`${kw} ${joined()}\``);
    const sortTypes: Raw[] = [this.term()];
    while (kw === "data" && this.is("|")) {
      const bar = this.here();
      this.pos += 1;
      if (shared) {
        throw parseError(bar, `\`data ${joined()} … : T | …\` mixes the two forms of a mutual declaration`);
      }
      names.push(this.name("after `|` (another sort of the same declaration)"));
      this.expect(":", "after a further sort's name (`| B : (δ : Δ) → Type ℓ`)");
      sortTypes.push(this.term());
    }
    const w = this.next();
    if (w === undefined) throw parseError(this.end, `expected \`where\` after \`${kw} ${joined()} … : … Type ℓ\``);
    if (!(w[0].t === "Reserved" && w[0].word === "where")) {
      throw parseError(w[1].start, `expected \`where\` after \`${kw} ${joined()} … : … Type ℓ\`, found ${describe(w[0])}`);
    }
    const cons: [string, Span, Raw][] = [];
    if (this.pos < this.toks.length) {
      const firstAt = this.toks[this.pos]?.[1].start ?? 0;
      const col = this.lines.col(firstAt);
      if (this.lines.line(firstAt) === this.lines.line(start)) {
        throw parseError(firstAt, "put each constructor on its own line under `where`");
      }
      const starts = [this.pos];
      for (let k = this.pos + 1; k < this.toks.length; k++) {
        const prev = this.toks[k - 1]?.[1].start ?? 0;
        const here = this.toks[k]?.[1].start ?? 0;
        if (this.lines.line(here) === this.lines.line(prev)) continue;
        const c = this.lines.col(here);
        if (c === col) starts.push(k);
        else if (c < col) {
          throw parseError(here, "constructor lines must share one indentation; a continuation line is indented deeper");
        }
      }
      starts.push(this.toks.length);
      for (let w2 = 0; w2 + 1 < starts.length; w2++) {
        const from = starts[w2] ?? 0;
        const to = starts[w2 + 1] ?? 0;
        const sub = new Parser(this.lines, this.toks.slice(from, to), this.toks[to - 1]?.[1].end ?? this.end);
        const cn = sub.name("as a constructor name");
        sub.expect(":", `after the constructor name \`${cn.name}\``);
        const cty = sub.term();
        const rest = sub.toks[sub.pos];
        if (rest !== undefined) {
          throw parseError(rest[1].start, `unexpected ${describe(rest[0])} after constructor \`${cn.name}\`'s type`);
        }
        cons.push([cn.name, cn.span, cty]);
      }
      this.pos = this.toks.length;
    }
    return { names, levelParams, params, sortTypes, cons, span: { start, end: this.end } };
  }

  term(): Raw {
    return this.deeper(() => {
      const start = this.here();
      if (this.is("λ") || this.is("⟨") || this.is("let") || this.isPiBinder()) return this.termThatBinds(start);
      const a = this.app();
      return this.termRest(a, start);
    });
  }

  private termRest(a: Raw, start: number): Raw {
    const b = this.cofRest(a, start);
    if (this.is("×")) return this.sigmaRest(["_", b], start);
    return this.arrowRest(b, start);
  }

  private termThatBinds(start: number): Raw {
    if (this.eat("λ")) {
      if (this.eat("[")) {
        const phi = this.bracketed(() => this.cof());
        this.expect("]", "closing `λ [φ]`");
        this.expect(".", "after `λ [φ]`");
        const body = this.term();
        return { r: "LamP", cof: phi, body, span: { start, end: body.span.end } };
      }
      const binders: [BinderSort, string, Span][] = [];
      for (;;) {
        if (this.is("Ident")) {
          const n = this.name("as a λ binder");
          binders.push(["Term", n.name, n.span]);
        } else if (this.is("(")) {
          this.pos += 1;
          const xs: Named[] = [];
          while (this.is("Ident")) xs.push(this.name("as a λ binder"));
          if (xs.length === 0) {
            throw parseError(this.here(), "an annotated λ binder names at least one variable: `(i : 𝕀)`, `(φ ψ : 𝔽)`");
          }
          this.expect(":", "in an annotated λ binder `(i : 𝕀)` / `(φ : 𝔽)`");
          const s = this.next();
          let sort: BinderSort;
          if (s === undefined) throw parseError(this.end, "expected `𝕀` or `𝔽`");
          if (s[0].t === "𝕀") sort = "Interval";
          else if (s[0].t === "𝔽") sort = "Cof";
          else {
            throw parseError(s[1].start, `a λ binder is annotated only with its sort, \`𝕀\` or \`𝔽\` (the type of a term binder comes from the ascription); found ${describe(s[0])}`);
          }
          this.expect(")", "closing an annotated λ binder");
          for (const x of xs) binders.push([sort, x.name, x.span]);
        } else break;
      }
      if (binders.length === 0) throw parseError(this.here(), "λ needs at least one binder");
      this.expect(".", "after the λ binders (written `λ x y. body`, with a space after the dot)");
      let body = this.term();
      const end = body.span.end;
      for (const [sort, x, s] of binders.reverse()) body = { r: "Lam", sort, name: x, body, span: { start: s.start, end } };
      return body;
    }
    if (this.eat("⟨")) {
      const binders: Named[] = [];
      while (this.is("Ident")) binders.push(this.name("as a path binder"));
      if (binders.length === 0) throw parseError(this.here(), "⟨⟩ needs at least one binder");
      this.expect("⟩", "closing the path binders `⟨i⟩`");
      let body = this.term();
      const end = body.span.end;
      for (const x of binders.reverse()) body = { r: "PLam", name: x.name, body, span: { start: x.span.start, end } };
      return body;
    }
    if (this.eat("let")) {
      const x = this.name("after `let`");
      this.expect(":", "after the `let`-bound name (a `let` needs a type: `let x : A = t in u`)");
      const a = this.withNoEq(() => this.term());
      this.expect("=", "in `let x : A = t in u`");
      const t = this.term();
      this.expect("in", "in `let x : A = t in u`");
      const u = this.term();
      return { r: "Let", name: x.name, type: a, value: t, body: u, span: { start, end: u.span.end } };
    }
    const groups: [Named[], Raw][] = [];
    while (this.isPiBinder()) groups.push(this.binderGroup());
    if (this.is("×")) {
      const g = groups[0];
      if (groups.length > 1 || g === undefined || g[0].length !== 1) {
        throw parseError(start, "each component of a `×` type is its own parenthesized binder of one name, with `×` between components: write `(a : A) × (b : B) × C`, not `(a b : A) × C` or `(a : A) (b : B) × C`");
      }
      return this.sigmaRest([g[0][0]?.name ?? "_", g[1]], start);
    }
    this.expect("→", "after binders `(x : A)` (`→` for a Π type, `×` for a positional record type)");
    let cod = this.term();
    const end = cod.span.end;
    for (const [xs, a] of groups.reverse()) {
      const s = xs[0]?.span.start ?? start;
      cod = xs.length === 1
        ? { r: "Pi", name: xs[0]?.name ?? "_", dom: a, cod, span: { start: s, end } }
        : { r: "Pis", names: xs.map((x) => x.name), dom: a, cod, span: { start: s, end } };
    }
    return cod;
  }

  private arrowRest(a: Raw, start: number): Raw {
    if (!this.eat("→")) return a;
    const b = this.term();
    return { r: "Pi", name: "_", dom: a, cod: b, span: { start, end: b.span.end } };
  }

  private binderGroup(): [Named[], Raw] {
    this.pos += 1;
    const xs: Named[] = [];
    while (this.is("Ident")) xs.push(this.name("as a binder"));
    this.expect(":", "in a binder `(x : A)`");
    const a = this.bracketed(() => this.term());
    this.expect(")", "closing a binder `(x : A)`");
    return [xs, a];
  }

  private sigmaRest(first: [string, Raw], start: number): Raw {
    const comps: [string, Raw][] = [first];
    let lastNamed: Named | null = null;
    while (this.eat("×")) {
      lastNamed = null;
      if (this.isPiBinder()) {
        const [xs, a] = this.binderGroup();
        const x = xs[0];
        if (xs.length !== 1 || x === undefined) {
          throw parseError(xs[0]?.span.start ?? this.here(), "each component of a `×` type binds one name: write `(a : A) × (b : A) × C`, not `(a b : A) × C`");
        }
        lastNamed = x;
        comps.push([x.name, a]);
      } else comps.push(["_", this.cof()]);
    }
    if (lastNamed !== null && this.is("→")) {
      throw parseError(lastNamed.span.start, `\`${lastNamed.name}\` would not be in scope after this \`→\`: \`×\` binds tighter than \`→\`, so this reads as a function out of the whole product; parenthesize the function type, \`(a : A) × ((y : B) → C)\``);
    }
    const end = comps[comps.length - 1]?.[1].span.end ?? start;
    return this.arrowRest({ r: "Sigma", comps, span: { start, end } }, start);
  }

  /** At `(`: is this `( name+ :`, a binder, rather than a parenthesized term? */
  private isPiBinder(): boolean {
    if (!this.is("(")) return false;
    let k = 1;
    while (this.is("Ident", k)) k += 1;
    return k > 1 && this.is(":", k);
  }

  private cof(): Raw {
    const start = this.here();
    return this.cofRest(this.app(), start);
  }

  private cofRest(a: Raw, start: number): Raw {
    let x = this.conjRest(a, start);
    while (this.eat("∨")) {
      const s = this.here();
      const b = this.conjRest(this.app(), s);
      x = { r: "CofOr", left: x, right: b, span: { start, end: b.span.end } };
    }
    return x;
  }

  private conjRest(a: Raw, start: number): Raw {
    let x = this.eqnRest(a, start);
    while (this.eat("∧")) {
      const s = this.here();
      const b = this.eqnRest(this.app(), s);
      x = { r: "CofAnd", left: x, right: b, span: { start, end: b.span.end } };
    }
    return x;
  }

  private withNoEq<T>(f: () => T): T {
    const saved = this.noEq;
    this.noEq = true;
    try {
      return f();
    } finally {
      this.noEq = saved;
    }
  }

  private bracketed<T>(f: () => T): T {
    const saved = this.noEq;
    this.noEq = false;
    try {
      return f();
    } finally {
      this.noEq = saved;
    }
  }

  private eqnRest(a: Raw, start: number): Raw {
    if (!this.noEq && this.eat("=")) {
      const b = this.app();
      return { r: "CofEq", left: a, right: b, span: { start, end: b.span.end } };
    }
    return a;
  }

  private parenBinder(context: string): [string, Raw] {
    this.expect("(", `${context}: a binder is written \`(i. A)\``);
    const x = this.name(`as the bound interval variable ${context}`);
    this.expect(".", `${context}: a binder is written \`(i. A)\``);
    const t = this.term();
    this.expect(")", `closing the binder ${context}`);
    return [x.name, t];
  }

  private faces<T>(body: () => T): Face<T>[] {
    return this.bracketed(() => this.facesInner(body));
  }

  private facesInner<T>(body: () => T): Face<T>[] {
    const out: Face<T>[] = [];
    if (this.eat("]")) return out;
    for (;;) {
      const cof = this.cof();
      this.expect("↦", "after a face's cofibration (`φ ↦ …`)");
      out.push({ cof, body: body() });
      if (this.eat("|")) continue;
      this.expect("]", "closing a system `[ … ]`");
      return out;
    }
  }

  private app(): Raw {
    return this.deeper(() => {
      const start = this.here();
      if (!this.startsAtom()) return this.appOfAKeyword(start);
      const opens = this.is("(");
      let head = this.proj();
      const closes = this.toks[this.pos - 1]?.[0].t === ")";
      if (opens && closes && this.startsAtom()) head = { r: "Paren", term: head, span: { start, end: this.prevEnd() } };
      return this.appRest(head, start);
    });
  }

  private appOfAKeyword(start: number): Raw {
    const tok = this.peek();
    const span = (): Span => ({ start, end: this.prevEnd() });
    let f: Raw;
    switch (tok?.t) {
      case "the": {
        this.pos += 1;
        const a = this.proj();
        const t = this.proj();
        f = { r: "The", type: a, term: t, span: span() };
        break;
      }
      case "Ext": {
        this.pos += 1;
        this.expect("(", "after `Ext`: `(i j. A)`");
        const xs: string[] = [];
        while (!this.eat(".")) xs.push(this.name("as a bound dimension of `Ext (i j. A)`").name);
        if (xs.length === 0) throw parseError(this.here(), "`Ext` binds at least one dimension: `Ext (i. A) […]`");
        const a = this.term();
        this.expect(")", "closing `Ext (i j. A)`");
        this.expect("[", "after `Ext (ī. A)`: the boundary `[φ ↦ u | …]`");
        const faces = this.bracketed(() => this.facesInner(() => this.term()));
        return { r: "Ext", names: xs, family: a, faces, span: span() };
      }
      case "PathP": {
        this.pos += 1;
        const [x, a] = this.parenBinder("after `PathP`");
        const l = this.proj();
        const r = this.proj();
        return { r: "PathP", name: x, family: a, left: l, right: r, span: span() };
      }
      case "Path": {
        this.pos += 1;
        const a = this.proj();
        const l = this.proj();
        const r = this.proj();
        return { r: "PathP", name: "_", family: a, left: l, right: r, span: span() };
      }
      case "coe":
      case "fcoe": {
        this.pos += 1;
        const from = this.proj();
        const to = this.proj();
        const [x, a] = this.parenBinder(`after \`${tok.t} r s\``);
        const t = this.proj();
        f = { r: tok.t === "coe" ? "Coe" : "FCoe", from, to, name: x, line: a, term: t, span: span() };
        break;
      }
      case "tcoe": {
        this.pos += 1;
        const from = this.proj();
        const to = this.proj();
        const [x, a] = this.parenBinder("after `tcoe r s`");
        this.expect("⟨", "after `tcoe r s (z. X ps)`: the argument's index tuple `⟨e₁, …⟩`");
        const es = this.bracketed(() => {
          const out: Raw[] = [];
          if (!this.is("⟩")) {
            out.push(this.term());
            while (this.eat(",")) out.push(this.term());
          }
          return out;
        });
        this.expect("⟩", "closing the index tuple of `tcoe`");
        const t = this.proj();
        f = { r: "TCoe", from, to, name: x, line: a, indices: es, term: t, span: span() };
        break;
      }
      case "hcom": {
        this.pos += 1;
        const from = this.proj();
        const to = this.proj();
        const type = this.proj();
        this.expect("[", "after `hcom r s A`: the tubes `[φ ↦ i. t | …]`");
        const tubes = this.faces(() => {
          const x = this.name("as a tube's bound interval variable (`φ ↦ i. t`)");
          this.expect(".", "after a tube's binder (`φ ↦ i. t`)");
          return { name: x.name, body: this.term() };
        });
        const cap = this.proj();
        f = { r: "HCom", from, to, type, tubes, cap, span: span() };
        break;
      }
      case "in_s":
      case "out_s": {
        this.pos += 1;
        const t = this.proj();
        f = { r: tok.t === "in_s" ? "InS" : "OutS", term: t, span: span() };
        break;
      }
      case "V":
      case "vin":
      case "vproj": {
        this.pos += 1;
        const n = tok.t === "V" ? 4 : tok.t === "vin" ? 6 : 5;
        const parts: Raw[] = [];
        for (let k = 0; k < n; k++) parts.push(this.proj());
        f = { r: tok.t === "V" ? "V" : tok.t === "vin" ? "VIn" : "VProj", parts, span: span() };
        break;
      }
      case "box": {
        this.pos += 1;
        const from = this.proj();
        const to = this.proj();
        const type = this.proj();
        this.expect("[", "after `box r s A`: the sides `[φ ↦ (i. B) u | …]`");
        const sides = this.faces(() => {
          const [x, b] = this.parenBinder("in a box's side `φ ↦ (i. B) u`: its tube");
          return { name: x, tube: b, side: this.proj() };
        });
        const cap = this.proj();
        f = { r: "Box", from, to, type, sides, cap, span: span() };
        break;
      }
      case "cap": {
        this.pos += 1;
        const from = this.proj();
        const to = this.proj();
        const type = this.proj();
        this.expect("[", "after `cap r s A`: the type's tubes `[φ ↦ i. B | …]`");
        const tubes = this.faces(() => {
          const x = this.name("as a tube's bound interval variable (`φ ↦ i. B`)");
          this.expect(".", "after a tube's binder (`φ ↦ i. B`)");
          return { name: x.name, body: this.term() };
        });
        const t = this.proj();
        f = { r: "Cap", from, to, type, tubes, term: t, span: span() };
        break;
      }
      case "Sub": {
        this.pos += 1;
        const a = this.proj();
        this.expect("[", "after `Sub A`: the boundary `[φ ↦ u]`");
        const [phi, u] = this.bracketed((): [Raw, Raw] => {
          const phi2 = this.cof();
          this.expect("↦", "in `Sub A [φ ↦ u]`");
          return [phi2, this.term()];
        });
        this.expect("]", "closing `Sub A [φ ↦ u]`");
        return { r: "SubTy", type: a, cof: phi, term: u, span: span() };
      }
      case "Υ": {
        this.pos += 1;
        const c = this.name("after `Υ` (the definition whose symbol it is)");
        return { r: "CofSym", name: c.name, nameSpan: c.span, span: { start, end: c.span.end } };
      }
      case "Type": {
        this.pos += 1;
        const l = this.levelAtom();
        return { r: "Type", level: l, span: span() };
      }
      case "Lit": {
        const n = this.next();
        if (n === undefined || n[0].t !== "Lit") throw parseError(start, "expected a literal");
        f = { r: "Lit", text: n[0].text, span: n[1] };
        break;
      }
      default:
        f = this.atom();
    }
    return this.appRest(f, start);
  }

  private appRest(head: Raw, start: number): Raw {
    let f = head;
    for (;;) {
      if (this.startsAtom()) {
        const x = this.proj();
        f = { r: "App", fn: f, arg: x, span: { start, end: x.span.end } };
      } else if (this.eat("@")) {
        const dims: Raw[] = [this.atom()];
        while (this.startsAtom()) dims.push(this.atom());
        f = { r: "ExtApp", term: f, dims, span: { start, end: this.prevEnd() } };
      } else return f;
    }
  }

  private fieldName(): Named {
    const n = this.toks[this.pos];
    if (n !== undefined && n[0].t === "Num") {
      this.pos += 1;
      return { name: String(n[0].n), span: n[1] };
    }
    return this.name("as a record field");
  }

  private startsAtom(): boolean {
    const t = this.peek();
    if (t === undefined) return false;
    switch (t.t) {
      case "Ident":
      case "Marked":
      case "?":
      case "(":
      case "{":
      case "record":
      case "[":
      case "Num":
      case "𝕀":
      case "𝔽":
      case "⊤":
      case "⊥":
      case "*":
        return true;
      case "Reserved":
        return t.word === "elim";
      default:
        return false;
    }
  }

  private proj(): Raw {
    const start = this.here();
    let inParens = this.is("(");
    let t = this.atom();
    let afterAName = !inParens && t.r === "Var";
    for (;;) {
      const p = this.peek();
      if (p?.t !== "Proj") return t;
      if (inParens) {
        inParens = false;
        t = { r: "Paren", term: t, span: { start, end: this.prevEnd() } };
      }
      this.pos += 1;
      const levels = afterAName && this.levelArgsFollow() ? this.levelArgs() : [];
      afterAName = false;
      t = { r: "Proj", term: t, field: p.name, levels, span: { start, end: this.prevEnd() } };
    }
  }

  /** `{ℓ, …}` follows: a `{` not followed by `name :` (a record type) nor by `}`. */
  private levelArgsFollow(): boolean {
    return this.is("{") && !this.is("}", 1) && !((this.is("Ident", 1) || this.is("Num", 1)) && this.is(":", 2));
  }

  private levelArgs(): RawLevel[] {
    this.pos += 1;
    const ls = [this.level()];
    while (this.eat(",")) ls.push(this.level());
    this.expect("}", "closing the level arguments");
    return ls;
  }

  private named(name: string, past: number, s: Span): Raw {
    if (!this.levelArgsFollow()) return { r: "Var", name, past, span: s };
    const levels = this.levelArgs();
    return { r: "Inst", name, past, levels, span: { start: s.start, end: this.prevEnd() } };
  }

  private atom(): Raw {
    return this.deeper(() => {
      const start = this.here();
      if (!this.eat("(")) return this.atomWithNoParenthesis(start);
      const t = this.bracketed(() => this.term());
      this.expect(")", "closing a parenthesis");
      return t;
    });
  }

  private atomWithNoParenthesis(start: number): Raw {
    const n = this.next();
    if (n === undefined) throw parseError(this.end, "expected a term, found the end of the declaration");
    const [tok, s] = n;
    const span = (): Span => ({ start, end: this.prevEnd() });
    switch (tok.t) {
      case "Ident":
        return this.named(tok.name, 0, s);
      case "Marked":
        return this.named(tok.name, tok.past, s);
      case "?":
        return { r: "Hole", span: s };
      case "𝕀":
        return { r: "I", span: s };
      case "𝔽":
        return { r: "CofTy", span: s };
      case "⊤":
        return { r: "CofTop", span: s };
      case "⊥":
        return { r: "CofBot", span: s };
      case "*":
        return { r: "Star", span: s };
      case "Num":
        if (tok.n === 0) return { r: "I0", span: s };
        if (tok.n === 1) return { r: "I1", span: s };
        throw parseError(s.start, `the number ${tok.n} is not a term (only the interval's endpoints 0 and 1 are)`);
      case "[":
        return this.bracketed(() => this.bracketAtom(start));
      case "Reserved": {
        if (tok.word !== "elim") break;
        const x = this.name("after `elim` (the sort to eliminate)");
        const ls: RawLevel[] = [];
        if (this.eat("{")) {
          ls.push(this.level());
          while (this.eat(",")) ls.push(this.level());
          this.expect("}", "closing the eliminator's level arguments");
        }
        return { r: "Elim", sort: x.name, levels: ls, span: span() };
      }
      case "{": {
        const fields: [string, Raw][] = [];
        if (!this.is("}")) {
          for (;;) {
            const f = this.fieldName();
            this.expect(":", "after a field name in a record type `{f : A; …}`");
            fields.push([f.name, this.bracketed(() => this.term())]);
            if (!this.eat(";")) break;
          }
        }
        this.expect("}", "closing a record type");
        return { r: "RecTy", fields, span: span() };
      }
      case "record": {
        this.expect("{", "after `record`");
        const fields: [string, Raw][] = [];
        if (!this.is("}")) {
          for (;;) {
            const f = this.fieldName();
            this.expect("=", "after a field name in a record literal `record {f = t; …}`");
            fields.push([f.name, this.term()]);
            if (!this.eat(";")) break;
          }
        }
        this.expect("}", "closing a record literal");
        return { r: "Rec", fields, span: span() };
      }
      case "Type":
        throw parseError(s.start, "`Type ℓ` in argument position needs parentheses: `(Type ℓ)`");
      default:
        break;
    }
    throw parseError(s.start, `expected a term, found ${describe(tok)}`);
  }

  private bracketAtom(start: number): Raw {
    const span = (): Span => ({ start, end: this.prevEnd() });
    if (this.eat("]")) return { r: "Sys", faces: [], span: span() };
    const phi = this.cof();
    if (this.eat("]")) return { r: "PrfTy", cof: phi, span: span() };
    this.expect("↦", "in `[φ]` or `[φ ↦ t | …]`");
    const faces: Face<Raw>[] = [{ cof: phi, body: this.term() }];
    if (this.eat("|")) {
      if (this.is("]")) throw parseError(this.here(), "a face `φ ↦ t` is expected after `|`: a system has no trailing bar");
      faces.push(...this.faces(() => this.term()));
    } else this.expect("]", "closing a system `[ … ]`");
    return { r: "Sys", faces, span: span() };
  }

  private level(): RawLevel {
    return this.deeper(() => {
      const start = this.here();
      let l = this.levelAtom();
      if (this.eat("+")) {
        const n = this.next();
        if (n === undefined) throw parseError(this.end, "expected a number after `+` in a level");
        if (n[0].t !== "Num") throw parseError(n[1].start, `expected a number after \`+\` in a level, found ${describe(n[0])}`);
        l = { r: "Plus", level: l, n: n[0].n, span: { start, end: n[1].end } };
      }
      if (this.eat("⊔")) {
        const r = this.level();
        l = { r: "Max", left: l, right: r, span: { start, end: r.span.end } };
      }
      return l;
    });
  }

  private levelAtom(): RawLevel {
    const n = this.next();
    if (n === undefined) throw parseError(this.end, "expected a universe level");
    const [tok, s] = n;
    if (tok.t === "Num") return { r: "Num", n: tok.n, span: s };
    if (tok.t === "Ident") return { r: "Var", name: tok.name, span: s };
    if (tok.t === "(") {
      const l = this.level();
      this.expect(")", "closing a parenthesized level");
      return l;
    }
    throw parseError(s.start, `expected a universe level, found ${describe(tok)}`);
  }
}

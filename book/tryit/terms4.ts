// The grammar from chapter 11 on: chapter 4's terms, and the interval,
// faces, extension types, coe and hcom. Levels and refusals are
// chapter 4's, from terms.ts. Nothing here checks anything.

import { type Level, lvl, showLevel, Refusal } from "./terms.ts";

export type { Level } from "./terms.ts";
export { lvl, lv, lsuc, lmax, levelEq, lsubst, showLevel, wholeLevel, Refusal, refuse } from "./terms.ts";

// Chapter 4's terms, as in terms.ts.
export type CoreTerm =
  | { tag: "var"; idx: number }
  | { tag: "free"; name: string }
  | { tag: "type"; level: Level }
  | { tag: "const"; name: string; levels: Level[] }
  | { tag: "pi"; name: string; dom: Term; cod: Term }
  | { tag: "lam"; name: string; body: Term }
  | { tag: "app"; fn: Term; arg: Term }
  | { tag: "the"; type: Term; term: Term }
  | { tag: "let"; name: string; type: Term; value: Term; body: Term }
  | { tag: "recty"; fields: Field[] }
  | { tag: "rec"; fields: { name: string; value: Term }[] }
  | { tag: "proj"; term: Term; field: string }
  | { tag: "data"; name: string; levels: Level[] }
  | { tag: "con"; sort: string; con: string; args: Term[] }
  | { tag: "elim"; sort: string; levels: Level[] };

// Chapter 11: the interval and the faces. A dimension variable is an
// ordinary var: dimensions and terms share one index space.
export type CubeTerm =
  | { tag: "I" } // 𝕀: it stands only as the domain of a Π
  | { tag: "end"; end: 0 | 1 } // the dimensions 0 and 1
  | { tag: "dlam"; name: string; body: Term } // λ𝕀 i. body
  | { tag: "eq"; r: Term; s: Term } // the face r = s
  | { tag: "and"; a: Term; b: Term } // φ ∧ ψ
  | { tag: "or"; a: Term; b: Term } // φ ∨ ψ
  | { tag: "top" } // ⊤, which always holds
  | { tag: "bot" } // ⊥, which never does
  | { tag: "split"; faces: Face[] }; // [φ₁ ↦ t₁ | …]

// Chapter 12: Ext (ī). A [φ ↦ u | …] binds ī in A and in each face.
export type PathTerm =
  | { tag: "ext"; names: string[]; type: Term; faces: Face[] }
  | { tag: "plam"; names: string[]; body: Term } // ⟨ī⟩ body
  | { tag: "papp"; fn: Term; dims: Term[] }; // e @ r̄

// Chapter 13: coe r s (z. A) t binds z in A; a tube φ ↦ z. u binds z in u.
export type KanTerm =
  | { tag: "coe"; r: Term; s: Term; name: string; line: Term; term: Term }
  | { tag: "hcom"; r: Term; s: Term; type: Term; tubes: Tube[]; cap: Term };

export type Term = CoreTerm | CubeTerm | PathTerm | KanTerm;

export type Field = { name: string; type: Term };

export type Face = { cof: Term; body: Term };

export type Tube = { cof: Term; name: string; body: Term };

// ---------------------------------------------------------------------
// Chapter 2's moves, over the bigger grammar
// ---------------------------------------------------------------------

type Leaf = Extract<Term, { tag: "var" | "free" }>;

export function mapVars(t: Term, f: (x: Leaf, depth: number) => Term, depth = 0): Term {
  return rebuild(t, (u, d) => (u.tag === "var" || u.tag === "free" ? f(u, d) : undefined), depth);
}

// Rebuild a term. `visit` sees each node first and may replace it;
// undefined means "keep this node and look inside it".
export function rebuild(t: Term, visit: (u: Term, depth: number) => Term | undefined, depth = 0): Term {
  const own = visit(t, depth);
  if (own !== undefined) return own;
  const go = (u: Term, d = depth): Term => rebuild(u, visit, d);
  const faces = (fs: Face[], d: number): Face[] => fs.map((f) => ({ cof: go(f.cof, d), body: go(f.body, d) }));
  switch (t.tag) {
    case "pi":
      return { ...t, dom: go(t.dom), cod: go(t.cod, depth + 1) };
    case "lam":
    case "dlam":
      return { ...t, body: go(t.body, depth + 1) };
    case "app":
      return { tag: "app", fn: go(t.fn), arg: go(t.arg) };
    case "the":
      return { tag: "the", type: go(t.type), term: go(t.term) };
    case "let":
      return { ...t, type: go(t.type), value: go(t.value), body: go(t.body, depth + 1) };
    case "recty":
      return { tag: "recty", fields: t.fields.map((x, k) => ({ name: x.name, type: go(x.type, depth + k) })) };
    case "rec":
      return { tag: "rec", fields: t.fields.map((x) => ({ name: x.name, value: go(x.value) })) };
    case "proj":
      return { ...t, term: go(t.term) };
    case "con":
      return { ...t, args: t.args.map((a) => go(a)) };
    case "eq":
      return { tag: "eq", r: go(t.r), s: go(t.s) };
    case "and":
    case "or":
      return { tag: t.tag, a: go(t.a), b: go(t.b) };
    case "split":
      return { tag: "split", faces: faces(t.faces, depth) };
    case "ext":
      return { ...t, type: go(t.type, depth + t.names.length), faces: faces(t.faces, depth + t.names.length) };
    case "plam":
      return { ...t, body: go(t.body, depth + t.names.length) };
    case "papp":
      return { tag: "papp", fn: go(t.fn), dims: t.dims.map((r) => go(r)) };
    case "coe":
      return { ...t, r: go(t.r), s: go(t.s), line: go(t.line, depth + 1), term: go(t.term) };
    case "hcom":
      return {
        ...t,
        r: go(t.r),
        s: go(t.s),
        type: go(t.type),
        tubes: t.tubes.map((u) => ({ cof: go(u.cof), name: u.name, body: go(u.body, depth + 1) })),
        cap: go(t.cap),
      };
    default:
      return t;
  }
}

export const bvar = (idx: number): Term => ({ tag: "var", idx });

export const shift = (t: Term, by: number): Term =>
  mapVars(t, (x, d) => (x.tag === "var" && x.idx >= d ? bvar(x.idx + by) : x));

export const abstract = (t: Term, name: string): Term =>
  mapVars(t, (x, d) => {
    if (x.tag === "free") return x.name === name ? bvar(d) : x;
    return x.idx >= d ? bvar(x.idx + 1) : x;
  });

// Bind several names at once: the last name becomes #0.
const abstractAll = (t: Term, names: string[]): Term => names.reduce(abstract, t);

export function mentions(t: Term, idx: number): boolean {
  let hit = false;
  mapVars(t, (x, d) => {
    if (x.tag === "var" && x.idx === idx + d) hit = true;
    return x;
  });
  return hit;
}

// ---------------------------------------------------------------------
// Builders: write with names, store with indices
// ---------------------------------------------------------------------

export const v = (name: string): Term => ({ tag: "free", name });
export const Type = (level: Level | number = 0): Term => ({
  tag: "type",
  level: typeof level === "number" ? lvl(level) : level,
});
export const c = (name: string, ...levels: Level[]): Term => ({ tag: "const", name, levels });
export const app = (fn: Term, ...args: Term[]): Term => args.reduce<Term>((f, arg) => ({ tag: "app", fn: f, arg }), fn);
export const the = (type: Term, term: Term): Term => ({ tag: "the", type, term });
export const Pi = (name: string, dom: Term, cod: Term): Term => ({ tag: "pi", name, dom, cod: abstract(cod, name) });
export const arrow = (dom: Term, cod: Term): Term => ({ tag: "pi", name: "_", dom, cod: shift(cod, 1) });
export const Let = (name: string, type: Term, value: Term, body: Term): Term => ({ tag: "let", name, type, value, body: abstract(body, name) });

export function Lam(names: string, body: Term): Term {
  return names.split(" ").reduceRight<Term>((acc, name) => ({ tag: "lam", name, body: abstract(acc, name) }), body);
}

export type Binder = [name: string, type: Term];
export const Pis = (binders: Binder[], body: Term): Term => binders.reduceRight((acc, [n, t]) => Pi(n, t, acc), body);

export function RecTy(fields: Binder[]): Term {
  return {
    tag: "recty",
    fields: fields.map(([name, type], k) => ({ name, type: fields.slice(0, k).reduce((acc, [earlier]) => abstract(acc, earlier), type) })),
  };
}

export const rec = (...fields: [string, Term][]): Term => ({ tag: "rec", fields: fields.map(([name, value]) => ({ name, value })) });
export const proj = (term: Term, field: string): Term => ({ tag: "proj", term, field });
export const data = (name: string, ...levels: Level[]): Term => ({ tag: "data", name, levels });
export const con = (sort: string, name: string, ...args: Term[]): Term => ({ tag: "con", sort, con: name, args });
export const elim = (sort: string, ...levels: Level[]): Term => ({ tag: "elim", sort, levels });

// The interval and the faces (chapter 11).
export const I: Term = { tag: "I" };
export const i0: Term = { tag: "end", end: 0 };
export const i1: Term = { tag: "end", end: 1 };
export const DLam = (name: string, body: Term): Term => ({ tag: "dlam", name, body: abstract(body, name) });
export const eq = (r: Term, s: Term): Term => ({ tag: "eq", r, s });
export const and = (a: Term, b: Term): Term => ({ tag: "and", a, b });
export const or = (a: Term, b: Term): Term => ({ tag: "or", a, b });
export const top: Term = { tag: "top" };
export const bot: Term = { tag: "bot" };
export const split = (...faces: [Term, Term][]): Term => ({ tag: "split", faces: faces.map(([cof, body]) => ({ cof, body })) });

// Extension types and paths (chapter 12).
export function Ext(names: string, A: Term, ...faces: [Term, Term][]): Term {
  const ns = names.split(" ");
  return { tag: "ext", names: ns, type: abstractAll(A, ns), faces: faces.map(([cof, body]) => ({ cof: abstractAll(cof, ns), body: abstractAll(body, ns) })) };
}
export const PLam = (names: string, body: Term): Term => ({ tag: "plam", names: names.split(" "), body: abstractAll(body, names.split(" ")) });
export const at = (fn: Term, ...dims: Term[]): Term => ({ tag: "papp", fn, dims });
export const PathP = (name: string, A: Term, a0: Term, a1: Term): Term => Ext(name, A, [eq(v(name), i0), a0], [eq(v(name), i1), a1]);

// Path A a b: A, a and b do not mention the bound dimension.
export const Path = (A: Term, a: Term, b: Term): Term => ({
  tag: "ext",
  names: ["i"],
  type: shift(A, 1),
  faces: [
    { cof: eq(bvar(0), i0), body: shift(a, 1) },
    { cof: eq(bvar(0), i1), body: shift(b, 1) },
  ],
});

// coe and hcom (chapter 13).
export const coe = (r: Term, s: Term, name: string, A: Term, t: Term): Term => ({ tag: "coe", r, s, name, line: abstract(A, name), term: t });
export const hcom = (r: Term, s: Term, A: Term, tubes: [cof: Term, name: string, body: Term][], cap: Term): Term => ({
  tag: "hcom",
  r,
  s,
  type: A,
  tubes: tubes.map(([cof, name, body]) => ({ cof, name, body: abstract(body, name) })),
  cap,
});

export function spine(t: Term): [Term, Term[]] {
  const args: Term[] = [];
  while (t.tag === "app") {
    args.unshift(t.arg);
    t = t.fn;
  }
  return [t, args];
}

// ---------------------------------------------------------------------
// Printing, in AnTT's notation
// ---------------------------------------------------------------------

const braces = (levels: Level[]): string => (levels.length === 0 ? "" : ` {${levels.map(showLevel).join(", ")}}`);

function pickIn(hint: string, scope: string[]): string {
  let name = hint === "_" ? "x" : hint;
  for (let i = 1; scope.includes(name); i++) name = `${hint}${i}`;
  return name;
}

export function show(t: Term, scope: string[] = [], nested = false): string {
  const wrap = (s: string): string => (nested ? `(${s})` : s);
  const sh = (u: Term, inner = scope, n = false): string => show(u, inner, n);
  const binders = (names: string[]): [string[], string[]] => {
    let inner = scope;
    const picked = names.map((n) => {
      const p = pickIn(n, inner);
      inner = [p, ...inner];
      return p;
    });
    return [picked, inner];
  };
  const faces = (fs: Face[], inner: string[]): string => `[${fs.map((f) => `${sh(f.cof, inner)} ↦ ${sh(f.body, inner)}`).join(" | ")}]`;
  switch (t.tag) {
    case "var":
      return scope[t.idx] ?? `#${t.idx - scope.length}`;
    case "free":
      return t.name;
    case "type": {
      const l = showLevel(t.level);
      return wrap(`Type ${/^[\p{L}\p{N}]+$/u.test(l) ? l : `(${l})`}`);
    }
    case "const":
    case "data":
      return t.levels.length === 0 ? t.name : wrap(`${t.name}${braces(t.levels)}`);
    case "elim":
      return wrap(`elim ${t.sort}${braces(t.levels)}`);
    case "con":
      return t.args.length === 0 ? t.con : wrap([t.con, ...t.args.map((a) => sh(a, scope, true))].join(" "));
    case "app": {
      const [head, args] = spine(t);
      const h = head.tag === "lam" || head.tag === "dlam" ? sh(head, scope, true) : sh(head, scope, args.length > 0);
      const shown = head.tag === "const" || head.tag === "data" || head.tag === "elim" ? h.replace(/^\((.*)\)$/, "$1") : h;
      return wrap([shown, ...args.map((a) => sh(a, scope, true))].join(" "));
    }
    case "lam":
    case "dlam": {
      const [[name], inner] = binders([t.name]);
      return wrap(`${t.tag === "lam" ? "λ" : "λ𝕀"} ${name}. ${sh(t.body, inner)}`);
    }
    case "pi": {
      const dom = sh(t.dom, scope, t.dom.tag === "pi" || t.dom.tag === "let");
      if (!mentions(t.cod, 0)) return wrap(`${dom} → ${sh(t.cod, ["_", ...scope])}`);
      const [[name], inner] = binders([t.name]);
      return wrap(`(${name} : ${sh(t.dom)}) → ${sh(t.cod, inner)}`);
    }
    case "the":
      return wrap(`the ${sh(t.type, scope, true)} ${sh(t.term, scope, true)}`);
    case "let": {
      const [[name], inner] = binders([t.name]);
      return wrap(`let ${name} : ${sh(t.type)} = ${sh(t.value)} in ${sh(t.body, inner)}`);
    }
    case "recty": {
      let inner = scope;
      const parts = t.fields.map((x) => {
        const s = `${x.name} : ${sh(x.type, inner)}`;
        inner = [x.name, ...inner];
        return s;
      });
      return `{${parts.join("; ")}}`;
    }
    case "rec":
      return wrap(`record {${t.fields.map((x) => `${x.name} = ${sh(x.value)}`).join("; ")}}`);
    case "proj":
      return `${sh(t.term, scope, true)}.${t.field}`;
    case "I":
      return "𝕀";
    case "end":
      return String(t.end);
    case "eq":
      return wrap(`${sh(t.r)} = ${sh(t.s)}`);
    case "and":
    case "or":
      return wrap(`${sh(t.a, scope, t.a.tag !== "eq" && t.a.tag !== t.tag)} ${t.tag === "and" ? "∧" : "∨"} ${sh(t.b, scope, t.b.tag !== "eq")}`);
    case "top":
      return "⊤";
    case "bot":
      return "⊥";
    case "split":
      return faces(t.faces, scope);
    case "ext": {
      const [names, inner] = binders(t.names);
      return wrap(`Ext (${names.join(" ")}). ${sh(t.type, inner, true)} ${faces(t.faces, inner)}`);
    }
    case "plam": {
      const [names, inner] = binders(t.names);
      return wrap(`⟨${names.join(" ")}⟩ ${sh(t.body, inner)}`);
    }
    case "papp":
      return wrap(`${sh(t.fn, scope, true)} @ ${t.dims.map((r) => sh(r, scope, true)).join(" ")}`);
    case "coe": {
      const [[z], inner] = binders([t.name]);
      return wrap(`coe ${sh(t.r, scope, true)} ${sh(t.s, scope, true)} (${z}. ${sh(t.line, inner)}) ${sh(t.term, scope, true)}`);
    }
    case "hcom": {
      const tubes = t.tubes.map((u) => {
        const [[z], inner] = binders([u.name]);
        return `${sh(u.cof)} ↦ ${z}. ${sh(u.body, inner)}`;
      });
      return wrap(`hcom ${sh(t.r, scope, true)} ${sh(t.s, scope, true)} ${sh(t.type, scope, true)} [${tubes.join(" | ")}] ${sh(t.cap, scope, true)}`);
    }
  }
}

// Run one check and print the verdict on a line.
export function attempt(label: string, check: () => Term | string | boolean | void): boolean {
  try {
    const result = check();
    const out = result === undefined ? "accepted" : typeof result === "object" ? show(result) : String(result);
    console.log(`${label.padEnd(24)} : ${out}`);
    return true;
  } catch (err) {
    if (err instanceof RangeError) {
      console.log(`${label.padEnd(24)} : not decided, out of stack`);
      return false;
    }
    if (!(err instanceof Refusal)) throw err;
    console.log(`${label.padEnd(24)} : refused, ${err.message}`);
    return false;
  }
}

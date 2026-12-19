// The grammar from chapter 4 on, and chapter 2's moves over it.
// Every kernel file imports this one. Nothing here checks anything.

// ---------------------------------------------------------------------
// Levels (chapter 4): max(n, α + k, β + j, …), kept in one normal form
// ---------------------------------------------------------------------

// `vars` maps a level parameter to its offset. The form is SATURATED:
// n is at least every offset, so α + 1 is stored as max(1, α + 1).
// Then two levels are equal exactly when their stored forms are equal.
export interface Level {
  readonly n: number;
  readonly vars: Readonly<Record<string, number>>;
}

export const lvl = (n: number): Level => ({ n, vars: {} });
export const lv = (name: string, k = 0): Level => ({ n: k, vars: { [name]: k } });

// The largest constant a level may be written with. Every sum of levels
// up to here is exact in a JavaScript number.
export const LEVEL_MAX = 2 ** 24;

// A level must be written with whole numbers: the constant from 0 to
// LEVEL_MAX, each offset from 0 to the constant. Without this check,
// 2 ** 60 + 1 === 2 ** 60, so Type ℓ would have type Type ℓ.
export function wholeLevel(l: Level): void {
  const whole = (k: number, max: number): boolean => Number.isInteger(k) && k >= 0 && k <= max;
  if (!whole(l.n, LEVEL_MAX)) refuse(`a level is a whole number from 0 to ${LEVEL_MAX}, not ${l.n}`);
  for (const [name, k] of Object.entries(l.vars)) {
    if (!whole(k, l.n)) refuse(`the offset of ${name} is a whole number from 0 to ${l.n}, not ${k}`);
  }
}

// ℓ + k
export function lsuc(l: Level, k = 1): Level {
  const vars: Record<string, number> = {};
  for (const [name, off] of Object.entries(l.vars)) vars[name] = off + k;
  return { n: l.n + k, vars };
}

// ℓ ⊔ ℓ′
export function lmax(a: Level, b: Level): Level {
  const vars: Record<string, number> = { ...a.vars };
  for (const [name, off] of Object.entries(b.vars)) vars[name] = Math.max(vars[name] ?? 0, off);
  return { n: Math.max(a.n, b.n), vars };
}

export function levelEq(a: Level, b: Level): boolean {
  const ka = Object.keys(a.vars);
  return a.n === b.n && ka.length === Object.keys(b.vars).length && ka.every((k) => a.vars[k] === b.vars[k]);
}

// Put levels in place of level parameters. A name the map lacks stays itself.
export function lsubst(l: Level, map: Readonly<Record<string, Level>>): Level {
  let out = lvl(l.n);
  for (const [name, off] of Object.entries(l.vars)) out = lmax(out, lsuc(map[name] ?? lv(name), off));
  return out;
}

export function showLevel(l: Level): string {
  const entries = Object.entries(l.vars).sort(([a], [b]) => a.localeCompare(b));
  const top = Math.max(0, ...entries.map(([, off]) => off));
  const parts = entries.length === 0 || l.n > top ? [String(l.n)] : [];
  for (const [name, off] of entries) parts.push(off === 0 ? name : `${name} + ${off}`);
  return parts.join(" ⊔ ");
}

// ---------------------------------------------------------------------
// Terms
// ---------------------------------------------------------------------

export type Term =
  | { tag: "var"; idx: number } // #0 is the nearest binder (chapter 2)
  | { tag: "free"; name: string } // a name bound by nothing; only the builders below use it
  | { tag: "type"; level: Level } // Type ℓ (chapter 4)
  | { tag: "const"; name: string; levels: Level[] } // a checked declaration (chapter 4)
  | { tag: "pi"; name: string; dom: Term; cod: Term } // (x : A) → B (chapter 4)
  | { tag: "lam"; name: string; body: Term } // λ x. body: no type on the binder (chapter 3)
  | { tag: "app"; fn: Term; arg: Term }
  | { tag: "the"; type: Term; term: Term } // the A t (chapter 3)
  | { tag: "let"; name: string; type: Term; value: Term; body: Term } // (chapter 7)
  | { tag: "recty"; fields: { name: string; type: Term }[] } // {a : A; b : B a} (chapter 7)
  | { tag: "rec"; fields: { name: string; value: Term }[] } // record {a = t; b = u}
  | { tag: "proj"; term: Term; field: string } // t.a
  | { tag: "data"; name: string; levels: Level[] } // a declared type's name, applied by app (chapter 8)
  | { tag: "con"; sort: string; con: string; args: Term[] } // a value of a declared type, at its own arguments only
  | { tag: "elim"; sort: string; levels: Level[] }; // the fold over a declared type, applied by app (chapter 9)

export type Field = { name: string; type: Term };

// ---------------------------------------------------------------------
// Chapter 2's moves, written once: rebuild a term, changing its variables
// ---------------------------------------------------------------------

type Leaf = Extract<Term, { tag: "var" | "free" }>;

// `depth` counts the binders of the term itself that we are under.
// In a record type, field k sits under the k fields before it.
export function mapVars(t: Term, f: (x: Leaf, depth: number) => Term, depth = 0): Term {
  return rebuild(t, (u, d) => (u.tag === "var" || u.tag === "free" ? f(u, d) : undefined), depth);
}

// Put levels in place of level parameters, everywhere in a term.
export function substLevels(t: Term, map: Readonly<Record<string, Level>>): Term {
  const ls = (levels: Level[]): Level[] => levels.map((l) => lsubst(l, map));
  return rebuild(t, (u) => {
    switch (u.tag) {
      case "type":
        return { tag: "type", level: lsubst(u.level, map) };
      case "const":
      case "data":
      case "elim":
        return { ...u, levels: ls(u.levels) };
      default:
        return undefined;
    }
  });
}

// Rebuild a term. `visit` sees each node first and may replace it;
// undefined means "keep this node and look inside it".
export function rebuild(t: Term, visit: (u: Term, depth: number) => Term | undefined, depth = 0): Term {
  const own = visit(t, depth);
  if (own !== undefined) return own;
  const go = (u: Term, d = depth): Term => rebuild(u, visit, d);
  switch (t.tag) {
    case "pi":
      return { ...t, dom: go(t.dom), cod: go(t.cod, depth + 1) };
    case "lam":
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
    default:
      return t;
  }
}

export const bvar = (idx: number): Term => ({ tag: "var", idx });

// Add `by` to every index that points outside the term.
export const shift = (t: Term, by: number): Term =>
  mapVars(t, (x, d) => (x.tag === "var" && x.idx >= d ? bvar(x.idx + by) : x));

// Replace #0 by `a`, and renumber what pointed past the removed binder.
export const instantiate = (t: Term, a: Term): Term =>
  mapVars(t, (x, d) => {
    if (x.tag !== "var" || x.idx < d) return x;
    return x.idx === d ? shift(a, d) : bvar(x.idx - 1);
  });

// The reverse: the free name becomes the index of a binder about to wrap `t`.
export const abstract = (t: Term, name: string): Term =>
  mapVars(t, (x, d) => {
    if (x.tag === "free") return x.name === name ? bvar(d) : x;
    return x.idx >= d ? bvar(x.idx + 1) : x;
  });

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
export const Let = (name: string, type: Term, value: Term, body: Term): Term => ({
  tag: "let",
  name,
  type,
  value,
  body: abstract(body, name),
});

// λ x y. body, for one name or several.
export function Lam(names: string, body: Term): Term {
  return names
    .split(" ")
    .reduceRight<Term>((acc, name) => ({ tag: "lam", name, body: abstract(acc, name) }), body);
}

// A binder list where each type may mention the names before it.
export type Binder = [name: string, type: Term];
export const Pis = (binders: Binder[], body: Term): Term => binders.reduceRight((acc, [n, t]) => Pi(n, t, acc), body);

// A record type. Each field's type may mention the fields before it.
export function RecTy(fields: Binder[]): Term {
  return {
    tag: "recty",
    fields: fields.map(([name, type], k) => ({
      name,
      type: fields.slice(0, k).reduce((acc, [earlier]) => abstract(acc, earlier), type),
    })),
  };
}

// A pair is a record with fields 0 and 1. That is all Σ is (chapter 7).
export const Sigma = (name: string, A: Term, B: Term): Term => RecTy([["0", A], ["1", subst1(B, name, "0")]]);
const subst1 = (t: Term, from: string, to: string): Term =>
  mapVars(t, (x) => (x.tag === "free" && x.name === from ? v(to) : x));

export const rec = (...fields: [string, Term][]): Term => ({
  tag: "rec",
  fields: fields.map(([name, value]) => ({ name, value })),
});
export const proj = (term: Term, field: string): Term => ({ tag: "proj", term, field });

export const data = (name: string, ...levels: Level[]): Term => ({ tag: "data", name, levels });
export const con = (sort: string, name: string, ...args: Term[]): Term => ({ tag: "con", sort, con: name, args });
export const elim = (sort: string, ...levels: Level[]): Term => ({ tag: "elim", sort, levels });

// f a b c  →  [f, [a, b, c]]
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

// Print a term for reading: each index becomes its binder's name.
export function show(t: Term, scope: string[] = [], nested = false): string {
  const wrap = (s: string): string => (nested ? `(${s})` : s);
  const pick = (hint: string): string => {
    let name = hint === "_" ? "x" : hint;
    for (let i = 1; scope.includes(name); i++) name = `${hint}${i}`;
    return name;
  };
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
      return t.levels.length === 0 ? t.name : wrap(`${t.name}${braces(t.levels)}`);
    case "data":
      return t.levels.length === 0 ? t.name : wrap(`${t.name}${braces(t.levels)}`);
    case "elim":
      return wrap(`elim ${t.sort}${braces(t.levels)}`);
    case "con":
      return t.args.length === 0 ? t.con : wrap([t.con, ...t.args.map((a) => show(a, scope, true))].join(" "));
    case "app": {
      const [head, args] = spine(t);
      const h = head.tag === "lam" ? show(head, scope, true) : show(head, scope, nested || args.length > 0);
      const shown = head.tag === "const" || head.tag === "data" || head.tag === "elim" ? h.replace(/^\((.*)\)$/, "$1") : h;
      return wrap([shown, ...args.map((a) => show(a, scope, true))].join(" "));
    }
    case "lam": {
      const names: string[] = [];
      let body: Term = t;
      let inner = scope;
      while (body.tag === "lam") {
        const name = pickIn(body.name, inner);
        names.push(name);
        inner = [name, ...inner];
        body = body.body;
      }
      return wrap(`λ ${names.join(" ")}. ${show(body, inner)}`);
    }
    case "pi": {
      const dom = show(t.dom, scope, t.dom.tag === "pi" || t.dom.tag === "let");
      if (!mentions(t.cod, 0)) return wrap(`${dom} → ${show(t.cod, ["_", ...scope])}`);
      const name = pick(t.name);
      return wrap(`(${name} : ${show(t.dom, scope)}) → ${show(t.cod, [name, ...scope])}`);
    }
    case "the":
      return wrap(`the ${show(t.type, scope, true)} ${show(t.term, scope, true)}`);
    case "let": {
      const name = pick(t.name);
      return wrap(`let ${name} : ${show(t.type, scope)} = ${show(t.value, scope)} in ${show(t.body, [name, ...scope])}`);
    }
    case "recty": {
      if (t.fields.length >= 2 && t.fields.every((f, k) => f.name === String(k))) return wrap(showPairs(t.fields, scope));
      let inner = scope;
      const parts = t.fields.map((x) => {
        const s = `${x.name} : ${show(x.type, inner)}`;
        inner = [x.name, ...inner];
        return s;
      });
      return `{${parts.join("; ")}}`;
    }
    case "rec":
      return wrap(`record {${t.fields.map((x) => `${x.name} = ${show(x.value, scope)}`).join("; ")}}`);
    case "proj":
      return `${show(t.term, scope, true)}.${t.field}`;
  }
}

// A record with fields 0, 1, … prints as AnTT writes a Σ: (x : A) × B x.
function showPairs(fields: Field[], scope: string[]): string {
  const [first, ...rest] = fields;
  if (first === undefined) return "{}";
  if (rest.length === 0) return show(first.type, scope, first.type.tag === "pi");
  const tail = rest.map((f, k) => ({ name: String(k), type: f.type }));
  const used = rest.some((f, k) => mentions(f.type, k));
  const name = pickIn("x", scope);
  const right = showPairs(tail, [name, ...scope]);
  return used ? `(${name} : ${show(first.type, scope)}) × ${right}` : `${show(first.type, scope, true)} × ${right}`;
}
function pickIn(hint: string, scope: string[]): string {
  let name = hint === "_" ? "x" : hint;
  for (let i = 1; scope.includes(name); i++) name = `${hint}${i}`;
  return name;
}

// Print a term the way the kernel stores it: indices, no names.
export function showIndices(t: Term, nested = false): string {
  const wrap = (s: string): string => (nested ? `(${s})` : s);
  switch (t.tag) {
    case "var":
      return `#${t.idx}`;
    case "app":
      return wrap(`${showIndices(t.fn, t.fn.tag !== "app")} ${showIndices(t.arg, true)}`);
    case "lam":
      return wrap(`λ. ${showIndices(t.body)}`);
    case "pi":
      return wrap(`(: ${showIndices(t.dom)}) → ${showIndices(t.cod)}`);
    default:
      return show(t, [], nested);
  }
}

// ---------------------------------------------------------------------
// How a checker says no
// ---------------------------------------------------------------------

export class Refusal extends Error {}
export const refuse = (why: string): never => {
  throw new Refusal(why);
};

// Run one check and print the verdict on a line. Running out of
// JavaScript stack is a limit, like fuel, but it gives no verdict.
export function attempt(label: string, check: () => Term | void): boolean {
  try {
    const result = check();
    console.log(`${label.padEnd(24)} : ${result === undefined ? "accepted" : show(result)}`);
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

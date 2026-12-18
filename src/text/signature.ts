/**
 * From a parsed `data` or `record` block to the kernel's declaration
 * (antt-text data.rs). Untrusted: the kernel checks the declaration again.
 *
 *   data X {ᾱ} (p₁ : A₁) … (pₙ : Aₙ) : (δ₁ : Δ₁) → … → Type ℓ where
 *     c : (x : A) → ((ȳ : B̄) → X p₁ … pₙ ē') → … → X p₁ … pₙ ē
 *
 * Each constructor type is resolved ONCE as an ordinary term, with the sorts
 * bound as placeholder variables outermost, then the parameters. It is then
 * classified on the de Bruijn term: an argument whose type, after its own Π
 * binders, is a placeholder applied to the parameters unchanged and then the
 * index terms is RECURSIVE; an argument in which no placeholder occurs is
 * EXTERNAL; any other occurrence is refused. The pieces are then moved into
 * the context the kernel expects (signatures.md R1): the parameters and the
 * earlier EXTERNAL fields only.
 */

import { levelEq, levelParam, type Level } from "../kernel/level.ts";
import type { DataDecl, RecordDecl } from "../kernel/kernel.ts";
import type { ConDecl, FieldDecl, SortDecl } from "../kernel/globals.ts";
import { mapSubterms, subterms, type Face, type Term, type TypedName } from "../kernel/term.ts";
import { ReadError, type Span } from "./lexer.ts";
import type { DataClause } from "./raw.ts";
import { Scope, type KnownCon, type NameEnv, type ProvisionalCons } from "./scope.ts";

/** Whether variable `i` (free in `t`) occurs in `t`. */
export function occurs(t: Term, i: number): boolean {
  if (t.tag === "Var") return t.index === i;
  return subterms(t).some(([u, k]) => occurs(u, i + k));
}

/** `t` with each free variable `i` replaced by variable `f(i)`. */
export function renameFree(t: Term, f: (i: number) => number, under = 0): Term {
  if (t.tag === "Var") return t.index < under ? t : { tag: "Var", index: f(t.index - under) + under };
  return mapSubterms(t, (u, k) => renameFree(u, f, under + k));
}
/** Sort marker `s` seen from `depth` is index `depth − 1 − s`; the markers are the outermost `ns` binders. */
function markerOf(i: number, depth: number, ns: number): number | null {
  return i < depth && i + ns >= depth ? depth - 1 - i : null;
}

/** If `t` is a sort marker applied to some arguments, which sort. */
function markerApp(t: Term, depth: number, ns: number): number | null {
  let h = t;
  while (h.tag === "App") h = h.fn;
  return h.tag === "Var" ? markerOf(h.index, depth, ns) : null;
}

function mentionsMarker(t: Term, depth: number, ns: number): boolean {
  for (let s = 0; s < ns; s++) if (occurs(t, depth - 1 - s)) return true;
  return false;
}

/**
 * `X a₁ … aₖ` must be `X p₁ … pₙ e₁ … eₘ`: the parameters, in order and
 * unchanged, then exactly `ni` index terms, which are returned.
 */
function splitTarget(t: Term, depth: number, ns: number, np: number, ni: number, inames: readonly string[]): Term[] | string {
  const args: Term[] = [];
  let h = t;
  while (h.tag === "App") {
    args.unshift(h.arg);
    h = h.fn;
  }
  if (args.length !== np + ni) {
    const shape =
      np === 0 && ni === 0
        ? "nothing"
        : ni === 0
          ? `exactly its ${np} parameter(s)`
          : np === 0
            ? `exactly its ${ni} index term(s) (\`${inames.join(" ")}\`)`
            : `exactly its ${np} parameter(s) and then ${ni} index term(s) (\`${inames.join(" ")}\`)`;
    return `the sort must be applied to ${shape}, but is given ${args.length} argument(s)`;
  }
  for (let k = 0; k < np; k++) {
    const a = args[k];
    if (a?.tag !== "Var" || a.index !== depth - 1 - ns - k) {
      return `the sort must be applied to its parameters unchanged; argument ${k + 1} varies, so it is an index: declare it after the colon, not as a parameter (signatures.md R3)`;
    }
  }
  return args.slice(np);
}

/**
 * The new level of each level of the resolution context [X̄, p̄, binders so
 * far]: `null` for a dropped one (a marker or a recursive binder).
 */
class Remap {
  readonly ns: number;
  readonly np: number;
  readonly map: (number | null)[] = [];
  next: number;
  constructor(ns: number, np: number) {
    this.ns = ns;
    this.np = np;
    for (let k = 0; k < ns; k++) this.map.push(null);
    for (let k = 0; k < np; k++) this.map.push(k);
    this.next = np;
  }
  push(kept: boolean): void {
    this.map.push(kept ? this.next++ : null);
  }
}

/**
 * Moves `t` from the resolution context [X̄, p̄, binders so far, ȳ<j] to the
 * kernel's [p̄, earlier EXTERNAL binders, ȳ<j]. Returns the binder position
 * of a recursive field `t` mentions, when it mentions one.
 */
function reindex(t: Term, depth: number, remap: Remap, ndoms: number): Term | { bad: number } {
  const base = remap.map.length;
  const dst = remap.next + ndoms;
  let bad: number | null = null;
  const out = renameFree(t, (i) => {
    const lvl = depth - 1 - i;
    const l2 = lvl < base ? (remap.map[lvl] ?? null) : remap.next + (lvl - base);
    if (l2 === null) {
      bad ??= lvl - remap.ns - remap.np;
      return i;
    }
    return dst - 1 - l2;
  });
  return bad === null ? out : { bad };
}

/**
 * A face of a boundary, read with the sort markers bound outermost: each
 * marker becomes its sort at the declaration's own levels. The markers are
 * the outermost binders, so no other index changes.
 */
function unmark(t: Term, depth: number, sortNames: readonly string[], levels: readonly Level[]): Term {
  const go = (u: Term, under: number): Term => {
    if (u.tag === "Var") {
      const lvl = depth + under - 1 - u.index;
      const sort = lvl >= 0 ? sortNames[lvl] : undefined;
      return sort === undefined ? u : { tag: "DataTy", sort, levels };
    }
    return mapSubterms(u, (v, k) => go(v, under + k));
  };
  return go(t, 0);
}

/** Splits `(δ₁ : Δ₁) → … → Type ℓ` into its telescope and `ℓ`. */
function splitSortType(t: Term): { indices: TypedName[]; level: Level } | null {
  const indices: TypedName[] = [];
  let cur = t;
  while (cur.tag === "Pi") {
    indices.push({ name: cur.name, type: cur.dom });
    cur = cur.cod;
  }
  return cur.tag === "Type" ? { indices, level: cur.level } : null;
}

/**
 * The kernel declaration of a parsed data block. The caller has checked its
 * names already (sorts and constructors distinct, none taken).
 */
export function buildData(env: NameEnv, dc: DataClause, maxSteps: number): DataDecl {
  const sortNames = dc.names.map((n) => n.name);
  const ns = sortNames.length;
  const first = sortNames[0] ?? "";
  const declName = sortNames.join(" | ");
  const fail = (kind: string, span: Span, message: string): never => {
    throw new ReadError(kind, message, span.start, first);
  };
  const levelParams = dc.levelParams;

  const pnames: string[] = [];
  const params: TypedName[] = [];
  for (const [x, a] of dc.params) {
    params.push({ name: x, type: new Scope(env, levelParams, { locals: pnames, maxSteps }).term(a) });
    pnames.push(x);
  }
  const np = pnames.length;

  if (dc.sortTypes.length !== ns && dc.sortTypes.length !== 1) {
    fail("Parse", dc.span, `\`${declName}\`: ${dc.sortTypes.length} declared types for ${ns} sorts; give one shared type, or one per sort`);
  }
  const teles: TypedName[][] = [];
  let level: Level | null = null;
  sortNames.forEach((name, k) => {
    const sty = dc.sortTypes.length === 1 ? dc.sortTypes[0] : dc.sortTypes[k];
    if (sty === undefined) return;
    const t = new Scope(env, levelParams, { locals: pnames, maxSteps }).term(sty);
    const split = splitSortType(t);
    if (split === null) {
      return fail("Parse", sty.span, `the declared type of \`${name}\` must be \`Type ℓ\`, or an index telescope ending in it: \`(n : ℕ) → Type ℓ\``);
    }
    if (level !== null && !levelEq(level, split.level)) {
      fail("Parse", sty.span, `the sorts of one declaration live in ONE universe: \`${name}\` is declared in a different one than \`${first}\` (signatures.md R6)`);
    }
    level = split.level;
    teles.push(split.indices);
  });
  const universe: Level | null = level;
  if (universe === null) return fail("Parse", dc.span, "a data declaration declares at least one sort");
  const nis = teles.map((t) => t.length);
  const inames = teles.map((t) => t.map((i) => i.name));

  const cons: ConDecl[] = [];
  const provisional: ProvisionalCons = new Map();
  for (const [cname, cspan, cty] of dc.cons) {
    const sc = new Scope(env, levelParams, { sortMarkers: { names: sortNames, params: pnames }, provisional, maxSteps });
    const whole = sc.term(cty);
    const npos = (m: string): never => fail("NotStrictlyPositive", cspan, `constructor \`${cname}\`: ${m}`);
    const perr = (m: string): never => fail("Parse", cspan, `constructor \`${cname}\`: ${m}`);
    const fields: FieldDecl[] = [];
    const dims: string[] = [];
    const remap = new Remap(ns, np);
    const mentionsRec = (place: string, bad: number): never => {
      const dim = dims[bad - fields.length];
      if (dim !== undefined) {
        return npos(`${place} mentions the dimension \`${dim}\`; a dimension is in scope in the boundary and nowhere else (signatures.md R1)`);
      }
      const f = fields[bad];
      const r = f === undefined || f.name === "_" ? `argument ${bad + 1}` : `\`${f.name}\``;
      return npos(`${place} mentions the recursive ${r}; only parameters and earlier non-recursive arguments may be used there (signatures.md R1)`);
    };
    const moved = (t: Term, depth: number, ndoms: number, place: string): Term => {
      const r = reindex(t, depth, remap, ndoms);
      return "bad" in r ? mentionsRec(place, r.bad) : r;
    };
    let cur = whole;
    let faces: Face[] = [];
    let target: { sort: number; indices: Term[] };
    for (;;) {
      const depth = ns + np + fields.length + dims.length;
      if (cur.tag === "Pi" && cur.dom.tag === "I") {
        // a dimension of a path constructor (hits.md): after all the fields
        dims.push(cur.name);
        remap.push(false);
        cur = cur.cod;
        continue;
      }
      if (cur.tag === "Pi" && dims.length !== 0) {
        return perr(`an argument follows the dimension \`${dims[0] ?? ""}\`; the dimensions come after all the fields`);
      }
      if (cur.tag === "Pi") {
        const a = cur.dom;
        const xdesc = cur.name === "_" ? `argument ${fields.length + 1}` : `\`${cur.name}\``;
        const doms: TypedName[] = [];
        let head = a;
        while (head.tag === "Pi") {
          doms.push({ name: head.name, type: head.dom });
          head = head.cod;
        }
        const hdepth = depth + doms.length;
        const s = markerApp(head, hdepth, ns);
        if (s !== null) {
          const idx = splitTarget(head, hdepth, ns, np, nis[s] ?? 0, inames[s] ?? []);
          if (typeof idx === "string") return perr(idx);
          const indices = idx.map((e) => {
            if (mentionsMarker(e, hdepth, ns)) npos(`a sort of \`${declName}\` occurs in an index of the recursive ${xdesc}; a sort cannot be indexed over itself`);
            return moved(e, hdepth, doms.length, `the type of ${xdesc}`);
          });
          const rdoms = doms.map((d, j) => {
            if (mentionsMarker(d.type, depth + j, ns)) {
              npos(`a sort of \`${declName}\` occurs in a domain of the recursive ${xdesc}; a sort may only be the target of an argument, never to the left of an arrow`);
            }
            return { name: d.name, type: moved(d.type, depth + j, j, `the type of ${xdesc}`) };
          });
          fields.push({ tag: "rec", name: cur.name, doms: rdoms, sort: s, indices });
          remap.push(false);
        } else if (mentionsMarker(a, depth, ns)) {
          npos(`a sort of \`${declName}\` occurs in the type of ${xdesc} other than as its target; this is the shape strict positivity forbids`);
        } else {
          fields.push({ tag: "ext", name: cur.name, type: moved(a, depth, 0, `the type of ${xdesc}`) });
          remap.push(true);
        }
        cur = cur.cod;
        continue;
      }
      if (cur.tag === "App" && cur.arg.tag === "Sys") {
        // the boundary `X p̄ ē [ξ ↦ m | …]`, under the markers, parameters, fields and dimensions
        const own = levelParams.map((_, k) => levelParam(k));
        faces = cur.arg.faces.map((fc) => ({ cof: unmark(fc.cof, depth, sortNames, own), body: unmark(fc.body, depth, sortNames, own) }));
        cur = cur.fn;
      }
      const s = markerApp(cur, depth, ns);
      if (s === null) {
        let what = np === 0 ? "" : ` applied to \`${pnames.join(" ")}\``;
        if (nis.some((n) => n !== 0)) what += ` ${np === 0 ? "applied to" : "and"} its index term(s)`;
        return perr(`the type must end in \`${declName}\`${what}`);
      }
      const idx = splitTarget(cur, depth, ns, np, nis[s] ?? 0, inames[s] ?? []);
      if (typeof idx === "string") return perr(idx);
      const indices = idx.map((e) => {
        if (mentionsMarker(e, depth, ns)) npos(`a sort of \`${declName}\` occurs in an index of the target; a sort cannot be indexed over itself`);
        return moved(e, depth, 0, "the target's indices");
      });
      target = { sort: s, indices };
      break;
    }
    const known: KnownCon = {
      name: cname,
      arity: fields.length,
      dims: dims.length,
      sortName: sortNames[target.sort] ?? first,
      sortIndex: target.sort,
      declName: first,
    };
    provisional.set(cname, known);
    cons.push({ name: cname, sort: target.sort, fields, indices: target.indices, dims, faces });
  }
  const sorts: SortDecl[] = sortNames.map((name, k) => ({ name, indices: teles[k] ?? [] }));
  return { levelParams, universe, params, sorts, cons };
}

/**
 * The kernel declaration of a parsed record block: parameters each in the
 * scope of the earlier ones, fields in the scope of the parameters and the
 * earlier fields. The record's own name is in scope nowhere in it.
 */
export function buildRecord(env: NameEnv, dc: DataClause, maxSteps: number): RecordDecl {
  const name = dc.names[0]?.name ?? "";
  const levelParams = dc.levelParams;
  const locals: string[] = [];
  const params: TypedName[] = [];
  for (const [x, a] of dc.params) {
    params.push({ name: x, type: new Scope(env, levelParams, { locals, maxSteps }).term(a) });
    locals.push(x);
  }
  const sty = dc.sortTypes[0];
  if (sty === undefined) throw new ReadError("Parse", `record \`${name}\` has no declared type`, dc.span.start, name);
  const t = new Scope(env, levelParams, { locals, maxSteps }).term(sty);
  if (t.tag !== "Type") {
    throw new ReadError("Parse", `the declared type of record \`${name}\` must be \`Type ℓ\`: records have parameters, not indices`, sty.span.start, name);
  }
  const fields: TypedName[] = [];
  const earlier: string[] = [];
  for (const [f, , ty] of dc.cons) {
    try {
      fields.push({ name: f, type: new Scope(env, levelParams, { locals, fields: earlier, maxSteps }).term(ty) });
    } catch (e) {
      if (e instanceof ReadError && e.kind === "UnboundName" && e.message.includes(`\`${name}\``)) {
        throw new ReadError(e.kind, `${e.message}; a record cannot mention itself: records are not recursive (use \`data\`)`, e.at, e.definition);
      }
      throw e;
    }
    earlier.push(f);
  }
  return { name, levelParams, universe: t.level, params, fields };
}

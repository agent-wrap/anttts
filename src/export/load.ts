/**
 * Loads a read file into a kernel (docs/export-format.md, all sections).
 * Nothing the file says about admission is believed: each item goes through
 * the kernel's door, which checks it again from its terms.
 *
 * - The first three items, the built-ins `Prim.Fiber`, `Prim.IsContr` and
 *   `Prim.Equiv`, are already in every kernel. They are held to it by
 *   digest: this kernel's own terms, encoded, must hash to the file's.
 * - The other four built-ins (`hcom:V`, `coe:V/along`, `coe:V/across`,
 *   `hcom:composite`) are AnTT's Kan rules as definitions. This kernel
 *   computes those rules in its own code (universe.ts) and keeps their names
 *   for itself, so each is checked as a definition in a separate kernel,
 *   under another name, and is not added.
 * - A definition, an axiom, a sealed constant, a proposition symbol and a
 *   record go to their doors as they stand.
 * - A data declaration's message holds what AnTT DERIVED; the signature the
 *   kernel needs stands beside it (§5). The signature is held to the
 *   derived types that are easy to derive (each sort's formation type, each
 *   constructor's type and term, and a path constructor's `sort_tm` and
 *   `fn_ty`), then moved into the kernel's own layout. The eliminator types
 *   and the computation rules are not compared: the kernel derives its own.
 *
 * Untrusted: it decides nothing. A wrong translation here is a refusal by
 * the kernel, or an item that differs from AnTT's.
 */

import { Kernel, type DataDecl, type Verdict } from "../kernel/kernel.ts";
import type { ConDecl, FieldDecl, SortDecl } from "../kernel/globals.ts";
import { levelParam, type Level } from "../kernel/level.ts";
import { PRELUDE } from "../kernel/prelude.ts";
import { mapSubterms, shift, type Face, type Term, type TypedName } from "../kernel/term.ts";
import { FormatError, refuse, Writer } from "./bytes.ts";
import { termToRaw, ToTerm, Unsupported } from "./convert.ts";
import { KERNEL_PRELUDE, readExport, type ExportFile, type ExportItem, type Message } from "./file.ts";
import { sha256, toHex } from "./sha256.ts";
import { Interner, TAG, writeRoot, type RawNode } from "./stream.ts";

export interface LoadError {
  /** `Format` (the file is not as the format says), `SignatureMismatch`, `PreludeMismatch`, `NotYetSupported`, or a kernel kind. */
  readonly kind: string;
  readonly message: string;
  /** The item, or null for an error in the header. */
  readonly item: string | null;
  readonly number: number | null;
}

export interface LoadResult {
  /** The items added to the kernel, in order (a data declaration by its first sort). */
  readonly admitted: readonly string[];
  /** The built-ins found equal, by digest, to this kernel's own. */
  readonly builtins: readonly string[];
  /** AnTT's Kan rules as definitions, checked in a separate kernel. */
  readonly helpers: readonly string[];
  readonly error: LoadError | null;
}

class Mismatch extends Error {
  readonly kind: string;

  constructor(kind: string, message: string) {
    super(message);
    this.kind = kind;
  }
}

/** Reads the bytes of a session's file and loads it. Never throws on bad input. */
export function loadExportBytes(kernel: Kernel, bytes: Uint8Array): LoadResult {
  let file: ExportFile;
  try {
    file = readExport(bytes);
  } catch (e) {
    if (e instanceof FormatError) return { admitted: [], builtins: [], helpers: [], error: { kind: "Format", message: e.message, item: null, number: null } };
    throw e;
  }
  return loadExport(kernel, file);
}

/** Loads a read file into `kernel`. The first error stops the load; the items before it stay admitted. */
export function loadExport(kernel: Kernel, file: ExportFile): LoadResult {
  const admitted: string[] = [];
  const builtins: string[] = [];
  const helpers: string[] = [];
  const tt = new ToTerm();
  for (const item of file.items) {
    const fail = (kind: string, message: string): LoadResult => ({ admitted, builtins, helpers, error: { kind, message, item: item.name, number: item.number } });
    try {
      if (KERNEL_PRELUDE.includes(item.name)) {
        if (PRELUDE.some((p) => p.name === item.name)) {
          holdBuiltin(item);
          builtins.push(item.name);
        } else {
          const v = checkHelper(item, tt);
          if (!v.ok) return fail(v.kind, `AnTT's built-in \`${item.name}\` is refused as a definition: ${v.message}`);
          helpers.push(item.name);
        }
        continue;
      }
      const v = admit(kernel, item, tt);
      if (!v.ok) return fail(v.kind, v.message);
      admitted.push(item.name);
    } catch (e) {
      if (e instanceof FormatError) return fail("Format", e.message);
      if (e instanceof Mismatch) return fail(e.kind, e.message);
      if (e instanceof Unsupported) return fail("NotYetSupported", e.message);
      throw e;
    }
  }
  return { admitted, builtins, helpers, error: null };
}

function message(m: (w: Writer) => void): string {
  const w = new Writer();
  m(w);
  return toHex(sha256(w.result()));
}

/** Holds a built-in of the file to this kernel's own, by the digests of its interface and body. */
function holdBuiltin(item: ExportItem): void {
  const mine = PRELUDE.find((p) => p.name === item.name)!;
  const iface = message((w) => {
    w.str("antt def iface");
    w.u32(1);
    writeRoot(w, termToRaw(mine.type));
  });
  const body = message((w) => {
    w.str("antt def body");
    writeRoot(w, termToRaw(mine.body));
  });
  if (iface !== item.digests[0] || body !== item.digests[1]) {
    throw new Mismatch("PreludeMismatch", `the file's \`${item.name}\` is not this kernel's built-in (${iface !== item.digests[0] ? "interface" : "body"} digest differs)`);
  }
}

function checkHelper(item: ExportItem, tt: ToTerm): Verdict {
  const [m0, m1] = item.messages;
  if (m0?.kind !== "def iface" || m1?.kind !== "def body") return refuse(`the built-in \`${item.name}\` has no body`);
  const scratch = new Kernel();
  return scratch.addDefinition({ name: `${item.name} (from the file)`, levelParams: item.beside.levelNames, type: tt.term(m0.type), body: tt.term(m1.body) });
}

function admit(kernel: Kernel, item: ExportItem, tt: ToTerm): Verdict {
  const [m0, m1] = item.messages as [Message, Message | undefined];
  const levelParams = item.beside.levelNames;
  switch (m0.kind) {
    case "def iface": {
      const type = tt.term(m0.type);
      if (m0.sealed) return kernel.addSealed({ name: item.name, levelParams, type });
      if (m1?.kind === "assumed") return kernel.addAxiom({ name: item.name, levelParams, type });
      if (m1?.kind === "def body") return kernel.addDefinition({ name: item.name, levelParams, type, body: tt.term(m1.body) });
      return refuse(`${item.name}: a definition with a body's message of kind ${m1?.kind}`);
    }
    case "symbol iface":
      return kernel.addSymbol({ name: item.name, bound: tt.term(m0.bound) });
    case "record": {
      const tele = (es: readonly { name: string; type: RawNode }[]): TypedName[] => es.map((e) => ({ name: e.name, type: tt.term(e.type) }));
      const params = tele(m0.params);
      const formation = pis(params.map((p) => p.type), { tag: "Type", level: m0.universe });
      same(formation, m0.formation, "SignatureMismatch", `${item.name}: the formation type is not (params) → Type at the record's universe`);
      return kernel.addRecord({ name: item.name, levelParams, universe: m0.universe, params, fields: tele(m0.fields) });
    }
    case "data":
      return kernel.addData(dataDecl(item, m0, tt));
    default:
      return refuse(`${item.name}: the first message is a ${m0.kind}`);
  }
}

const interner = new Interner();

function same(t: Term, raw: RawNode, kind: string, what: string): void {
  if (!interner.same(termToRaw(t), raw)) throw new Mismatch(kind, what);
}

function pis(doms: readonly Term[], cod: Term, name = "x"): Term {
  return doms.reduceRight<Term>((acc, dom) => ({ tag: "Pi", name, dom, cod: acc }), cod);
}

function lams(n: number, body: Term): Term {
  let t = body;
  for (let k = 0; k < n; k++) t = { tag: "Lam", name: "x", body: t };
  return t;
}

const v = (index: number): Term => ({ tag: "Var", index });
const app = (fn: Term, args: readonly Term[]): Term => args.reduce<Term>((f, arg) => ({ tag: "App", fn: f, arg }), fn);

/** The domains of the first `n` Πs of a raw type, and what stands after them. */
function rawPis(t: RawNode, n: number, what: string): { doms: RawNode[]; rest: RawNode } {
  const doms: RawNode[] = [];
  let cur = t;
  for (let k = 0; k < n; k++) {
    if (cur.tag !== TAG.Pi) throw new Mismatch("SignatureMismatch", `${what} has fewer than ${n} leading Πs`);
    doms.push(cur.kids[0]!);
    cur = cur.kids[1]!;
  }
  return { doms, rest: cur };
}

function scoped(n: RawNode, scope: number, what: string): void {
  if (n.needs > scope) refuse(`${what}: a variable is free beyond the ${scope} that its scope binds`);
}

/**
 * `t` with the context variables that `keep` marks false removed (index 0 of
 * `keep` is the innermost). Refuses a term that uses a removed variable.
 */
function strengthen(t: Term, keep: readonly boolean[], what: string): Term {
  const moved: number[] = [];
  let count = 0;
  for (const k of keep) moved.push(k ? count++ : -1);
  const go = (u: Term, under: number): Term => {
    if (u.tag === "Var") {
      if (u.index < under) return u;
      const j = u.index - under;
      const to = moved[j];
      if (to === undefined) return refuse(`${what}: variable ${u.index} is free beyond its scope`);
      if (to < 0) throw new Mismatch("SignatureMismatch", `${what} uses a recursive field, which the kernel's layout does not bind there`);
      return { tag: "Var", index: to + under };
    }
    return mapSubterms(u, (x, k) => go(x, under + k));
  };
  return go(t, 0);
}

function dataDecl(item: ExportItem, m: Message & { kind: "data" }, tt: ToTerm): DataDecl {
  const beside = item.beside.data;
  if (beside === null) return refuse(`${item.name}: a data declaration has no signature beside its message`);
  const what = item.name;
  const own: Level[] = Array.from({ length: m.arity }, (_, k) => levelParam(k));
  const np = beside.params.length;
  beside.params.forEach((p, k) => scoped(p.type, k, `${what}, parameter \`${p.name}\``));
  const params: TypedName[] = beside.params.map((p) => ({ name: p.name, type: tt.term(p.type) }));

  const sorts: SortDecl[] = m.sorts.map((s) => {
    const { doms, rest } = rawPis(s.formation, np + s.indices, `the formation type of \`${s.name}\``);
    doms.slice(0, np).forEach((d, k) => {
      if (!interner.same(d, beside.params[k]!.type)) throw new Mismatch("SignatureMismatch", `${what}: parameter ${k} is not the formation type's domain`);
    });
    same({ tag: "Type", level: m.universe }, rest, "SignatureMismatch", `${what}: the formation type of \`${s.name}\` does not end in Type at the declaration's universe`);
    return { name: s.name, indices: doms.slice(np).map((d, k) => ({ name: `x${k}`, type: tt.term(d) })) };
  });

  const cons: ConDecl[] = m.cons.map((c, ci) => {
    const cb = beside.cons[ci]!;
    const cw = `${what}, constructor \`${c.name}\``;
    const nf = cb.fields.length;
    const nd = c.dims;
    const sortName = m.sorts[c.sort]!.name;
    if (cb.kinds.length !== nf) refuse(`${cw}: ${cb.kinds.length} kinds for ${nf} fields`);
    cb.fields.forEach((f, j) => scoped(f.type, np + j, `${cw}, field \`${f.name}\``));
    cb.target.forEach((e) => scoped(e, np + nf, `${cw}, a target index`));
    c.faces.forEach((f) => scoped(f.term, np + nf + nd, `${cw}, a face`));
    if (cb.target.length !== m.sorts[c.sort]!.indices) refuse(`${cw}: ${cb.target.length} target indices for a sort with ${m.sorts[c.sort]!.indices}`);

    const fieldTypes = cb.fields.map((f) => tt.term(f.type));
    const targetIdx = cb.target.map((e) => tt.term(e));
    // X ps ē, under the parameters and all the fields
    const target = app({ tag: "DataTy", sort: sortName, levels: own }, [...Array.from({ length: np }, (_, k) => v(nf + np - 1 - k)), ...targetIdx]);
    const faces: Face[] = c.faces.map((f) => ({
      cof:
        f.eq.tag === "end"
          ? { tag: "CofEq", left: v(nd - 1 - f.eq.dim), right: { tag: f.eq.end === 0 ? "I0" : "I1" } }
          : { tag: "CofEq", left: v(nd - 1 - f.eq.lo), right: v(nd - 1 - f.eq.hi) },
      body: tt.term(f.term),
    }));
    const dims = cb.path?.dims ?? [];
    if (nd > 0 && cb.path === null) refuse(`${cw}: a path constructor with no dimension names beside it`);
    const end: Term = nd === 0 ? target : { tag: "Ext", names: [...dims], family: shift(target, nd), faces };
    same(pis([...params.map((p) => p.type), ...fieldTypes], end), c.ctorTy, "SignatureMismatch", `${cw}: its type is not the one its signature derives`);
    const tm: Term =
      nd === 0
        ? { tag: "Con", sort: sortName, con: c.name, args: Array.from({ length: nf }, (_, j) => v(nf - 1 - j)) }
        : dims.reduceRight<Term>(
            (body) => ({ tag: "ExtLam", name: "i", body }),
            app({ tag: "PCon", sort: sortName, con: c.name, levels: own }, Array.from({ length: np + nf + nd }, (_, k) => v(np + nf + nd - 1 - k))),
          );
    same(lams(np + nf, tm), c.ctorTm, "SignatureMismatch", `${cw}: its term is not the one its signature derives`);
    if (cb.path !== null) {
      same(target, cb.path.sortTm, "SignatureMismatch", `${cw}: sort_tm is not its target`);
      const dimsPi = Array.from({ length: nd }, (): Term => ({ tag: "I" }));
      same(pis([...params.map((p) => p.type), ...fieldTypes, ...dimsPi], shift(target, nd)), cb.path.fnTy, "SignatureMismatch", `${cw}: fn_ty is not its constant's type`);
    }

    // The kernel's layout: a field's type, a recursive field's domains and
    // indices, and the target's indices see the parameters and the EARLIER
    // EXTERNAL fields only (globals.ts FieldDecl); the faces see all fields.
    const isExt = cb.kinds.map((k) => k.tag === "ext");
    const outer = (j: number): boolean[] => [...isExt.slice(0, j).reverse(), ...Array.from({ length: np }, () => true)];
    const fields: FieldDecl[] = cb.fields.map((f, j): FieldDecl => {
      const kind = cb.kinds[j]!;
      const fw = `${cw}, field \`${f.name}\``;
      if (kind.tag === "ext") return { tag: "ext", name: f.name, type: strengthen(fieldTypes[j]!, outer(j), fw) };
      if (kind.sort >= m.sorts.length) refuse(`${fw}: a recursive field at sort ${kind.sort}`);
      const { doms, rest } = rawPis(f.type, kind.arity, fw);
      kind.indices.forEach((e) => scoped(e, np + j + kind.arity, `${fw}, an index`));
      const idx = kind.indices.map((e) => tt.term(e));
      const inst = app({ tag: "DataTy", sort: m.sorts[kind.sort]!.name, levels: own }, [
        ...Array.from({ length: np }, (_, k) => v(j + kind.arity + np - 1 - k)),
        ...idx,
      ]);
      same(inst, rest, "SignatureMismatch", `${fw}: its type does not end in the sort and indices its kind gives`);
      const under = (d: number): boolean[] => [...Array.from({ length: d }, () => true), ...outer(j)];
      return {
        tag: "rec",
        name: f.name,
        doms: doms.map((d, k) => ({ name: `y${k}`, type: strengthen(tt.term(d), under(k), fw) })),
        sort: kind.sort,
        indices: idx.map((e) => strengthen(e, under(kind.arity), fw)),
      };
    });
    const all = outer(nf);
    return {
      name: c.name,
      sort: c.sort,
      fields,
      indices: targetIdx.map((e) => strengthen(e, all, `${cw}, a target index`)),
      dims,
      faces,
    };
  });
  return { levelParams: item.beside.levelNames, universe: m.universe, params, sorts, cons };
}

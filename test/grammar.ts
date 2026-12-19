/**
 * Grammar conformance: the kernel's term grammar (src/kernel/term.ts) is
 * AnTT's, node by node, read from AnTT's own sources at run time.
 *
 *   bun run test/grammar.ts
 *
 * 1. Nodes (kernels/judge/src/term.rs): every `Node` variant is one of our
 *    tags or a listed exception, and the other way round; each has the
 *    children that its operand types give; and over each child AnTT's
 *    `binds()` binds as many variables as our `subterms()` says.
 * 2. Wire (docs/export-format.md §2): the tag numbers are those of
 *    src/export/stream.ts `TAG`, and the children marked ↑ are those where
 *    `bound()` binds.
 * 3. Places (docs/kernel/raw-terms.md §2, §3): `walk()` asks at each child
 *    for the class that the row of §3 gives. The row's text is pinned
 *    here, so that a changed row fails the check until it is read again.
 *
 * The checkout is found at ANTT_REPO, as in test/terms.ts.
 */

import { existsSync, readFileSync } from "node:fs";
import { join, resolve } from "node:path";
import { KernelError } from "../src/kernel/error.ts";
import type { Globals } from "../src/kernel/globals.ts";
import { Kernel } from "../src/kernel/kernel.ts";
import { subterms, type Tag, type Term } from "../src/kernel/term.ts";
import { walk, type Place } from "../src/kernel/walk.ts";
import { bound, TAG } from "../src/export/stream.ts";
import { Session } from "../src/text/session.ts";

const ANTT_REPO = resolve(process.env["ANTT_REPO"] ?? join(import.meta.dir, "..", "..", "rattle", "antt"));
const TERM_RS = join(ANTT_REPO, "kernels", "judge", "src", "term.rs");
const EXPORT_MD = join(ANTT_REPO, "docs", "export-format.md");
const RAW_MD = join(ANTT_REPO, "docs", "kernel", "raw-terms.md");
const TERM_TS = join(import.meta.dir, "..", "src", "kernel", "term.ts");

export const grammarSources = (): boolean => [TERM_RS, EXPORT_MD, RAW_MD].every(existsSync);

/** AnTT's nodes that have no term here, and why. */
const NOT_OURS: Record<string, string> = {
  Nat: "a native literal: this kernel has none, and src/export refuses Lit",
  Big: "a native literal",
  Char: "a native literal",
  Str: "a native literal",
  Moved: "the store's own, never read from a frame (term.rs); the judge's frame reader has no arm for it",
  Delay: "the store's own: a partial element for the evaluator",
  Later: "the store's own: evaluated when its head form is needed",
  Prim: "the store's own: an operation of kan.rs, made only from the judge's own text of its rules",
};

/** Our tags that have no node of AnTT's, and why. */
const NOT_THEIRS: Partial<Record<Tag, string>> = {
  Meta: "a metavariable: walk() refuses it (MetaInKernel); wire tag 12 is never in an admitted item",
};

/** A row of raw-terms.md: the former as the first column writes it, and its places as the last does. */
interface Row {
  readonly former: string;
  readonly places: string;
}

/** Classes of the places, in AnTT's order of the children (raw-terms.md §2): r, φ, t, K, D, N, S. */
type Cls = Place | "S";

interface Entry {
  readonly ours: Tag;
  /** AnTT's `Node` variant, and the store tag that `binds()` matches. */
  readonly node: string;
  readonly store: string;
  /** Our node with these children, in AnTT's order; `groups` repeats a variable part. */
  readonly build: (kids: Term[], groups: number) => Term;
  /** How often the variable part is repeated in the samples (2, or 1 where ours has a fixed count). */
  readonly groups?: number;
  /** `binds()`'s `first`: the operand before the children (Ext's number of dimensions). */
  readonly first?: number;
  /** Children whose class `walk()` is asked: one entry for each child, AnTT's order, one group. */
  readonly places?: { readonly at: Place; readonly cls: readonly Cls[]; readonly row: Row | null };
  /** The class of the variable that the bound children see, where their place is t. */
  readonly binds?: "term" | "dim" | "cof" | "proof";
}

const groupsOf = (xs: Term[], fixed: number, size: number): Term[][] => {
  const out: Term[][] = [];
  for (let k = fixed; k < xs.length; k += size) out.push(xs.slice(k, k + size));
  return out;
};
const lvl0 = { base: 0, terms: [] };

const ENTRIES: Entry[] = [
  // leaves
  { ours: "Var", node: "Var", store: "VAR", build: () => ({ tag: "Var", index: 0 }) },
  { ours: "Def", node: "Def", store: "DEF", build: () => ({ tag: "Def", name: "d", levels: [] }) },
  { ours: "Type", node: "Type", store: "TYPE", build: () => ({ tag: "Type", level: lvl0 }) },
  { ours: "DataTy", node: "Data", store: "DATATY", build: () => ({ tag: "DataTy", sort: "X", levels: [] }) },
  { ours: "Elim", node: "Elim", store: "ELIM", build: () => ({ tag: "Elim", sort: "X", levels: [] }) },
  { ours: "PCon", node: "PathCon", store: "PATHCON", build: () => ({ tag: "PCon", sort: "X", con: "c", levels: [] }) },
  { ours: "RecordTy", node: "Record", store: "RECORDTY", build: () => ({ tag: "RecordTy", name: "R", levels: [] }) },
  { ours: "I", node: "Interval", store: "ITYPE", build: () => ({ tag: "I" }) },
  { ours: "I0", node: "Zero", store: "I0", build: () => ({ tag: "I0" }) },
  { ours: "I1", node: "One", store: "I1", build: () => ({ tag: "I1" }) },
  { ours: "F", node: "CofSort", store: "COFTYPE", build: () => ({ tag: "F" }) },
  { ours: "CofTop", node: "Top", store: "COFTOP", build: () => ({ tag: "CofTop" }) },
  { ours: "CofBot", node: "Bot", store: "COFBOT", build: () => ({ tag: "CofBot" }) },
  { ours: "CofSym", node: "Sym", store: "COFSYM", build: () => ({ tag: "CofSym", name: "s" }) },
  { ours: "Prf", node: "Star", store: "PRF", build: () => ({ tag: "Prf" }) },
  // binders
  {
    ours: "Pi", node: "Pi", store: "PI",
    build: ([dom, cod]) => ({ tag: "Pi", name: "x", dom: dom!, cod: cod! }),
    places: { at: "t", cls: ["t", "t"], row: { former: "`(x : A) → B`", places: "A and B are t; x is a term" } },
    binds: "term",
  },
  {
    ours: "Lam", node: "Lam", store: "LAM",
    build: ([b]) => ({ tag: "Lam", name: "x", body: b! }),
    places: { at: "t", cls: ["t"], row: { former: "`λx. u`; `λ𝕀 i. u`, `⟨i⟩ u`; `λ𝔽 α. u`", places: "t under x; under i; under α" } },
    binds: "term",
  },
  {
    ours: "ILam", node: "Lam", store: "ILAM",
    build: ([b]) => ({ tag: "ILam", name: "i", body: b! }),
    places: { at: "t", cls: ["t"], row: { former: "`λx. u`; `λ𝕀 i. u`, `⟨i⟩ u`; `λ𝔽 α. u`", places: "t under x; under i; under α" } },
    binds: "dim",
  },
  {
    ours: "CLam", node: "Lam", store: "CLAM",
    build: ([b]) => ({ tag: "CLam", name: "α", body: b! }),
    places: { at: "t", cls: ["t"], row: { former: "`λx. u`; `λ𝕀 i. u`, `⟨i⟩ u`; `λ𝔽 α. u`", places: "t under x; under i; under α" } },
    binds: "cof",
  },
  {
    // Lam(Binder::Proof(φ), body): the binder's φ is a child too
    ours: "LamP", node: "Lam", store: "LAMP",
    build: ([c, b]) => ({ tag: "LamP", cof: c!, body: b! }),
    places: { at: "t", cls: ["φ", "t"], row: { former: "`λ[φ]. u`", places: "φ; t under a proof variable" } },
    binds: "proof",
  },
  {
    ours: "ExtLam", node: "ExtLam", store: "EXTLAM",
    build: ([b]) => ({ tag: "ExtLam", name: "i", body: b! }),
    places: { at: "t", cls: ["t"], row: { former: "`λx. u`; `λ𝕀 i. u`, `⟨i⟩ u`; `λ𝔽 α. u`", places: "t under x; under i; under α" } },
    binds: "dim",
  },
  {
    ours: "Let", node: "Let", store: "LET",
    build: ([ty, val, b]) => ({ tag: "Let", name: "x", type: ty!, value: val!, body: b! }),
    places: { at: "t", cls: ["K", "t", "t"], row: { former: "`let x : K = u in v`", places: "K, t; x is a term" } },
    binds: "term",
  },
  {
    ours: "RecTy", node: "RecTy", store: "RECTY",
    build: (xs) => ({ tag: "RecTy", fields: xs.map((type, k) => ({ name: `f${k}`, type })) }),
    places: { at: "t", cls: ["t", "t"], row: { former: "`{f₁ : A₁; …}`", places: "each Aₖ is t under the earlier fields" } },
    binds: "term",
  },
  {
    ours: "Ext", node: "Ext", store: "EXT", first: 2,
    build: ([fam, ...fs]) => ({ tag: "Ext", names: ["i", "j"], family: fam!, faces: groupsOf([fam!, ...fs], 1, 2).map(([cof, body]) => ({ cof: cof!, body: body! })) }),
    places: { at: "t", cls: ["t", "φ", "t"], row: { former: "`Ext (ī). A [φ₁ ↦ u₁ ∣ …]`, one binder or more", places: "all of it under ī: A is t, each φₖ is φ, each uₖ is t" } },
    binds: "dim",
  },
  {
    ours: "Coe", node: "Coe", store: "COE",
    build: ([r, s, line, arg]) => ({ tag: "Coe", r: r!, s: s!, name: "z", line: line!, arg: arg! }),
    places: { at: "t", cls: ["r", "r", "t", "t"], row: { former: "`coe r s (z. A) u`, `fcoe r s (z. A) u`", places: "r, r, t under z, t" } },
    binds: "dim",
  },
  {
    ours: "FCoe", node: "FCoe", store: "FCOE",
    build: ([r, s, line, arg]) => ({ tag: "FCoe", r: r!, s: s!, name: "z", line: line!, arg: arg! }),
    places: { at: "t", cls: ["r", "r", "t", "t"], row: { former: "`coe r s (z. A) u`, `fcoe r s (z. A) u`", places: "r, r, t under z, t" } },
    binds: "dim",
  },
  {
    // AnTT's order: r, s, line, term; then the indices
    ours: "TCoe", node: "TCoe", store: "TCOE",
    build: ([r, s, line, arg, ...indices]) => ({ tag: "TCoe", r: r!, s: s!, name: "z", line: line!, indices, arg: arg! }),
    places: { at: "t", cls: ["r", "r", "S", "t", "t"], row: { former: "`tcoe r s (z. A) ⟨ē⟩ u`", places: "r, r, S under z, each of ē is t, t" } },
  },
  {
    ours: "HCom", node: "HCom", store: "HCOM",
    build: ([r, s, type, cap, ...ts]) => ({ tag: "HCom", r: r!, s: s!, type: type!, cap: cap!, tubes: groupsOf([r!, ...ts], 1, 2).map(([cof, body]) => ({ cof: cof!, name: "z", body: body! })) }),
    places: { at: "t", cls: ["r", "r", "t", "t", "φ", "t"], row: { former: "`hcom r s A [φₖ ↦ z. uₖ] a`", places: "r, r, t; each φₖ is φ, each uₖ is t under z; t" } },
    binds: "dim",
  },
  {
    ours: "Cap", node: "Cap", store: "CAP",
    build: ([r, s, type, arg, ...ts]) => ({ tag: "Cap", r: r!, s: s!, type: type!, arg: arg!, tubes: groupsOf([r!, ...ts], 1, 2).map(([cof, body]) => ({ cof: cof!, name: "z", body: body! })) }),
    places: { at: "t", cls: ["r", "r", "t", "t", "φ", "t"], row: { former: "`cap r s A [ψₖ ↦ z. Bₖ] u`", places: "r, r, t; each ψₖ is φ, Bₖ is t under z; t" } },
    binds: "dim",
  },
  {
    ours: "Box", node: "Box", store: "BOX",
    build: ([r, s, type, cap, ...ss]) => ({ tag: "Box", r: r!, s: s!, type: type!, cap: cap!, sides: groupsOf([r!, ...ss], 1, 3).map(([cof, tube, side]) => ({ cof: cof!, name: "z", tube: tube!, side: side! })) }),
    places: { at: "t", cls: ["r", "r", "t", "t", "φ", "t", "t"], row: { former: "`box r s A [ψₖ ↦ (z. Bₖ) uₖ] a`", places: "r, r, t; each ψₖ is φ, Bₖ is t under z, uₖ is t; t" } },
    binds: "dim",
  },
  // no binders
  {
    ours: "The", node: "The", store: "THE",
    build: ([ty, t]) => ({ tag: "The", type: ty!, term: t! }),
    places: { at: "t", cls: ["K", "t"], row: { former: "`the K u`", places: "K, t" } },
  },
  {
    // AnTT's App is a spine; ours is binary, a spine of one argument
    ours: "App", node: "App", store: "APP", groups: 1,
    build: ([fn, arg]) => ({ tag: "App", fn: fn!, arg: arg! }),
    places: { at: "t", cls: ["t", "N"], row: { former: "`u N`", places: "t, N" } },
  },
  {
    ours: "Rec", node: "Rec", store: "REC",
    build: (xs) => ({ tag: "Rec", fields: xs.map((value, k) => ({ name: `f${k}`, value })) }),
    places: { at: "t", cls: ["t"], row: { former: "`record {f₁ = u₁; …}`, `u.f`, `in_s u`, `out_s u`", places: "t" } },
  },
  {
    ours: "Proj", node: "Proj", store: "PROJ",
    build: ([t]) => ({ tag: "Proj", term: t!, field: "f" }),
    places: { at: "t", cls: ["t"], row: { former: "`record {f₁ = u₁; …}`, `u.f`, `in_s u`, `out_s u`", places: "t" } },
  },
  {
    ours: "InS", node: "InS", store: "INS",
    build: ([t]) => ({ tag: "InS", term: t! }),
    places: { at: "t", cls: ["t"], row: { former: "`record {f₁ = u₁; …}`, `u.f`, `in_s u`, `out_s u`", places: "t" } },
  },
  {
    ours: "OutS", node: "OutS", store: "OUTS",
    build: ([t]) => ({ tag: "OutS", term: t! }),
    places: { at: "t", cls: ["t"], row: { former: "`record {f₁ = u₁; …}`, `u.f`, `in_s u`, `out_s u`", places: "t" } },
  },
  {
    // the probes' globals declare P with mk : ℕ → ℕ → P
    ours: "Con", node: "Con", store: "CON",
    build: (args) => ({ tag: "Con", sort: "P", con: "mk", args }),
    places: { at: "t", cls: ["t", "t"], row: { former: "`c ū`, c a constructor that has no dimension", places: "as many t as c has fields" } },
  },
  {
    ours: "ExtApp", node: "ExtApp", store: "EXTAPP",
    build: ([t, ...dims]) => ({ tag: "ExtApp", term: t!, dims }),
    places: { at: "t", cls: ["t", "r"], row: { former: "`e @ r̄`, one r or more", places: "t; each of r̄ is r" } },
  },
  {
    ours: "Sys", node: "Sys", store: "SYS",
    build: (xs) => ({ tag: "Sys", faces: groupsOf(xs, 0, 2).map(([cof, body]) => ({ cof: cof!, body: body! })) }),
    places: { at: "t", cls: ["φ", "t"], row: { former: "`[φ₁ ↦ u₁ ∣ …]`", places: "each φₖ is φ" } },
  },
  {
    ours: "SubTy", node: "Sub", store: "SUBTY",
    build: ([ty, cof, t]) => ({ tag: "SubTy", type: ty!, cof: cof!, term: t! }),
    places: { at: "K", cls: ["K", "φ", "t"], row: { former: "`K [φ ↦ u]`", places: "K, φ, t" } },
  },
  {
    ours: "V", node: "V", store: "VTY",
    build: ([r, a, b, e]) => ({ tag: "V", r: r!, a: a!, b: b!, e: e! }),
    places: { at: "t", cls: ["r", "t", "t", "t"], row: { former: "`V r A B e`, `vin r A B e u v`, `vproj r A B e u`", places: "r, and every other place is t" } },
  },
  {
    ours: "VIn", node: "VIn", store: "VIN",
    build: ([r, a, b, e, u, v]) => ({ tag: "VIn", r: r!, a: a!, b: b!, e: e!, u: u!, v: v! }),
    places: { at: "t", cls: ["r", "t", "t", "t", "t", "t"], row: { former: "`V r A B e`, `vin r A B e u v`, `vproj r A B e u`", places: "r, and every other place is t" } },
  },
  {
    ours: "VProj", node: "VProj", store: "VPROJ",
    build: ([r, a, b, e, arg]) => ({ tag: "VProj", r: r!, a: a!, b: b!, e: e!, arg: arg! }),
    places: { at: "t", cls: ["r", "t", "t", "t", "t"], row: { former: "`V r A B e`, `vin r A B e u v`, `vproj r A B e u`", places: "r, and every other place is t" } },
  },
  // cofibrations and the proof sort: section 2 names their places
  {
    ours: "CofEq", node: "Eq", store: "COFEQ",
    build: ([l, r]) => ({ tag: "CofEq", left: l!, right: r! }),
    places: { at: "φ", cls: ["r", "r"], row: null },
  },
  {
    ours: "CofAnd", node: "And", store: "COFAND",
    build: ([l, r]) => ({ tag: "CofAnd", left: l!, right: r! }),
    places: { at: "φ", cls: ["φ", "φ"], row: null },
  },
  {
    ours: "CofOr", node: "Or", store: "COFOR",
    build: ([l, r]) => ({ tag: "CofOr", left: l!, right: r! }),
    places: { at: "φ", cls: ["φ", "φ"], row: null },
  },
  {
    ours: "PrfTy", node: "PrfSort", store: "PRFTYPE",
    build: ([c]) => ({ tag: "PrfTy", cof: c! }),
    places: { at: "D", cls: ["φ"], row: null },
  },
];

/** The children that a node's operand types give: a fixed number, then groups of a size, or none. */
function childShape(sig: string, node: string): { fixed: number; group: number } {
  let fixed = 0;
  let group = 0;
  for (const op of sig.split(/,(?![^[]*\])/).map((s) => s.trim()).filter((s) => s !== "")) {
    let m: RegExpExecArray | null;
    if (op === "Tm") fixed += 1;
    else if ((m = /^\[Tm; (\d+)\]$/.exec(op)) !== null) fixed += Number(m[1]);
    else if (op === "&'a [Tm]") group = 1;
    else if ((m = /^&'a \[\[Tm; (\d+)\]\]$/.exec(op)) !== null) group = Number(m[1]);
    else if (op.includes("Tm")) throw new Error(`${node}: an operand type ${op} that this check does not know`);
  }
  return { fixed, group };
}

/** `pub enum <name> { … }` of term.rs: each variant and its operand types. */
function rustEnum(src: string, head: string): Map<string, string> {
  const start = src.indexOf(head);
  if (start < 0) throw new Error(`term.rs has no \`${head}\``);
  const body = src.slice(start + head.length, src.indexOf("\n}", start));
  const out = new Map<string, string>();
  for (const line of body.split("\n")) {
    const m = /^\s{4}(\w+)(?:\((.*)\))?,\s*$/.exec(line);
    if (m !== null) out.set(m[1]!, m[2] ?? "");
  }
  return out;
}

/** `binds()` of term.rs, each arm read as a function of k and first. */
function rustBinds(src: string): (tag: string, first: number, k: number) => number {
  const start = src.indexOf("fn binds(");
  if (start < 0) throw new Error("term.rs has no `fn binds(`");
  const body = src.slice(start, src.indexOf("\n}", start));
  const arms: { tags: string[]; f: (k: number, first: number) => number }[] = [];
  let other: ((k: number, first: number) => number) | null = null;
  for (const line of body.split("\n")) {
    const m = /^\s*([A-Z0-9_ |]+|_)\s*=>\s*(.+?),?\s*$/.exec(line);
    if (m === null) continue;
    const js = m[2]!.replace(/u32::from\(/g, "Number(").replace(/ as u32/g, "");
    if (!/^[\w\s()=<>%&|+*-]+$/.test(js)) throw new Error(`binds(): an arm this check cannot read: ${m[2]}`);
    const f = new Function("k", "first", `return ${js};`) as (k: number, first: number) => number;
    if (m[1]!.trim() === "_") other = f;
    else arms.push({ tags: m[1]!.split("|").map((s) => s.trim()), f });
  }
  if (other === null) throw new Error("binds() has no `_` arm");
  const rest = other;
  return (tag, first, k) => (arms.find((a) => a.tags.includes(tag))?.f ?? rest)(k, first);
}

/** Our tags, from term.ts's `readonly tag: "X"`. */
function ourTags(): Set<string> {
  return new Set([...readFileSync(TERM_TS, "utf8").matchAll(/readonly tag: "(\w+)"/g)].map((m) => m[1]!));
}

/** The rows of a Markdown table: the lines of `| a | b |`, as cells. */
function rows(md: string): string[][] {
  return md
    .split("\n")
    .filter((l) => l.startsWith("|") && !l.startsWith("|---"))
    .map((l) => l.slice(1, l.lastIndexOf("|")).split(/(?<!\\)\|/).map((c) => c.trim()));
}

export interface GrammarReport {
  nodes: number;
  tags: number;
  children: number;
  wireTags: number;
  places: number;
  mismatches: string[];
}

function probeGlobals(): Globals {
  const kernel = new Kernel();
  const o = new Session(kernel).load(`data ℕ : Type 0 where
  zero : ℕ
  suc : ℕ → ℕ

data P : Type 0 where
  mk : ℕ → ℕ → P
`);
  if (o.error !== null) throw new Error(`the probes' globals: ${o.error.message}`);
  return kernel.globals;
}

export function grammarCheck(): GrammarReport {
  const rs = readFileSync(TERM_RS, "utf8");
  const report: GrammarReport = { nodes: 0, tags: 0, children: 0, wireTags: 0, places: 0, mismatches: [] };
  const bad = (m: string): void => {
    report.mismatches.push(m);
  };

  // 1. nodes
  const nodes = rustEnum(rs, "pub enum Node<'a> {");
  const binder = rustEnum(rs, "pub enum Binder {");
  if (binder.get("Proof") !== "Tm") bad(`Binder::Proof is no longer Proof(Tm): ${binder.get("Proof")}`);
  const storeTags = new Set((/tags!\(([\s\S]*?)\);/.exec(rs)?.[1] ?? "").split(",").map((s) => s.trim()).filter((s) => s !== ""));
  const binds = rustBinds(rs);
  const tags = ourTags();
  report.nodes = nodes.size;
  report.tags = tags.size;
  for (const node of nodes.keys()) {
    if (!(node in NOT_OURS) && !ENTRIES.some((e) => e.node === node)) bad(`AnTT's node ${node} has no tag here and no reason`);
  }
  for (const node of Object.keys(NOT_OURS)) if (!nodes.has(node)) bad(`${node} is listed as AnTT's but term.rs has no such node`);
  for (const tag of tags) {
    if (!(tag in NOT_THEIRS) && !ENTRIES.some((e) => e.ours === tag)) bad(`our tag ${tag} has no node of AnTT's and no reason`);
  }
  for (const e of ENTRIES) {
    if (!tags.has(e.ours)) bad(`${e.ours} is listed but term.ts has no such tag`);
    const sig = nodes.get(e.node);
    if (sig === undefined) {
      bad(`${e.ours}: term.rs has no node ${e.node}`);
      continue;
    }
    if (!storeTags.has(e.store)) bad(`${e.ours}: term.rs has no store tag ${e.store}`);
    const shape = childShape(sig, e.node);
    const fixed = shape.fixed + (e.store === "LAMP" ? 1 : 0);
    const groups = shape.group === 0 ? 0 : (e.groups ?? 2);
    const n = fixed + groups * shape.group;
    const markers = Array.from({ length: n }, (_, k): Term => ({ tag: "Var", index: 1000 + k }));
    const sample = e.build(markers, groups);
    const subs = subterms(sample);
    if (subs.length !== n) {
      bad(`${e.ours}: ${subs.length} children here, ${n} from AnTT's ${e.node}(${sig})`);
      continue;
    }
    markers.forEach((m, k) => {
      report.children++;
      const found = subs.find(([u]) => u === m);
      const theirs = binds(e.store, e.first ?? 0, k);
      if (found === undefined) bad(`${e.ours}: child ${k} is not a child of our node`);
      else if (found[1] !== theirs) bad(`${e.ours}: child ${k} stands under ${found[1]} binders here, ${theirs} in AnTT's binds()`);
    });
  }

  // 2. wire
  const md = readFileSync(EXPORT_MD, "utf8");
  const section2 = md.slice(md.indexOf("## 2."), md.indexOf("## 3."));
  const docTags = new Map<string, number>();
  const docUp = new Map<string, string[]>();
  for (const cells of rows(section2)) {
    const first = cells[0] ?? "";
    if (/^\d+$/.test(first) && cells.length === 4) {
      const name = cells[1] === "back-reference" ? "Back" : cells[1]!;
      docTags.set(name, Number(first));
      docUp.set(name, (cells[3] ?? "").split(";"));
    } else if (/^\d+ \w+/.test(first) && cells.length === 3) {
      for (const m of first.matchAll(/(\d+) (\w+)/g)) {
        docTags.set(m[2]!, Number(m[1]));
        docUp.set(m[2]!, (cells[2] ?? "").split(";"));
      }
    }
  }
  const ours = new Map<string, number>(Object.entries(TAG));
  report.wireTags = docTags.size;
  for (const [name, n] of docTags) if (ours.get(name) !== n) bad(`wire tag ${name}: ${n} in export-format.md, ${ours.get(name)} in stream.ts`);
  for (const [name, n] of ours) if (docTags.get(name) !== n) bad(`wire tag ${name} = ${n} in stream.ts is not in export-format.md`);
  for (const [name, segs] of docUp) {
    const tag = ours.get(name);
    if (tag === undefined) continue;
    segs.forEach((seg, place) => {
      const want = name === "RecTy" ? place : seg.includes("↑") ? 1 : 0;
      if (bound(tag, place) !== want) bad(`wire ${name}, child ${place} (${seg.trim()}): ${want} binder(s) in export-format.md, ${bound(tag, place)} in bound()`);
    });
  }

  // 3. places
  const raw = rows(readFileSync(RAW_MD, "utf8"));
  const g = probeGlobals();
  const accepts = (t: Term, at: Place): boolean => {
    try {
      walk(g, t, 1, 0, at);
      return true;
    } catch (e) {
      if (e instanceof KernelError) return false;
      throw e;
    }
  };
  const spec: Term = { tag: "DataTy", sort: "ℕ", levels: [] };
  const probes: [string, (under: number) => Term][] = [
    ["term", (u) => ({ tag: "Var", index: u })],
    ["dim", () => ({ tag: "I0" })],
    ["cof", () => ({ tag: "CofTop" })],
    ["proof", () => ({ tag: "Prf" })],
    ["pretype", () => ({ tag: "Pi", name: "i", dom: { tag: "I" }, cod: { tag: "Type", level: lvl0 } })],
    ["interval", () => ({ tag: "I" })],
    ["spec", () => spec],
  ];
  const CLASS: Record<Cls, string> = {
    t: "term spec",
    K: "term pretype spec",
    D: "term pretype interval spec",
    N: "term dim cof proof spec",
    r: "dim",
    φ: "cof",
    S: "spec",
  };
  const fill = (cls: Cls, under: number): Term =>
    cls === "r" ? { tag: "I0" } : cls === "φ" ? { tag: "CofTop" } : cls === "S" ? spec : { tag: "Var", index: under };
  for (const e of ENTRIES) {
    const p = e.places;
    if (p === undefined) continue;
    if (p.row !== null) {
      const row = raw.find((c) => c[0] === p.row!.former);
      if (row === undefined) bad(`${e.ours}: raw-terms.md has no row ${p.row.former}`);
      else if (row[row.length - 1] !== p.row.places) bad(`${e.ours}: raw-terms.md's row ${p.row.former} now gives its places as "${row[row.length - 1]}"; read it again`);
    }
    // one group (two children where the form's own count asks for them), so that the probes see each child once
    const n = p.cls.length;
    const marks = Array.from({ length: n }, (_, k): Term => ({ tag: "Var", index: 1000 + k }));
    const subs = subterms(e.build(marks, 1));
    const under = marks.map((m) => subs.find(([u]) => u === m)?.[1] ?? 0);
    const kids = (j: number, x: Term): Term[] => p.cls.map((c, k) => (k === j ? x : fill(c, under[k] ?? 0)));
    if (!accepts(e.build(kids(-1, spec), 1), p.at)) {
      bad(`${e.ours}: walk() refuses the sample with each child of its class`);
      continue;
    }
    p.cls.forEach((cls, j) => {
      report.places++;
      const got = probes.filter(([, mk]) => accepts(e.build(kids(j, mk(under[j] ?? 0)), 1), p.at)).map(([name]) => name).join(" ");
      if (got !== CLASS[cls]) bad(`${e.ours}: child ${j} takes [${got}], the class ${cls} of raw-terms.md takes [${CLASS[cls]}]`);
    });
    // the class of the bound variable, seen through a form whose place asks for it
    if (e.binds !== undefined) {
      const j = p.cls.findIndex((c, k) => c === "t" && (under[k] ?? 0) > 0);
      if (j < 0) bad(`${e.ours}: no bound child at a place t`);
      else {
        const outer: Term = { tag: "Var", index: under[j]! };
        const x: Term = { tag: "Var", index: 0 };
        const seen: [string, Term][] = [
          ["term", x],
          ["dim", { tag: "ExtApp", term: outer, dims: [x] }],
          ["cof", { tag: "Sys", faces: [{ cof: x, body: outer }] }],
          ["proof", { tag: "App", fn: outer, arg: x }],
        ];
        // a proof variable stands at no place (raw-terms.md §2: an argument N is a term, a dimension, a cofibration or *)
        const cls = seen.find(([, t]) => accepts(e.build(kids(j, t), 1), p.at))?.[0] ?? "proof";
        if (cls !== e.binds) bad(`${e.ours}: the variable it binds is a ${cls} here; raw-terms.md §2 says ${e.binds}`);
      }
    }
  }
  return report;
}

if (import.meta.main) {
  const r = grammarCheck();
  console.log(`grammar: ${r.nodes} nodes of AnTT's, ${r.tags} tags here; ${r.children} children by binds(); ${r.wireTags} wire tags; ${r.places} places by walk(); ${r.mismatches.length} mismatches`);
  for (const m of r.mismatches) console.log(`  ${m}`);
  process.exit(r.mismatches.length > 0 ? 1 : 0);
}

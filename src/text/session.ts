/**
 * Loading a core text (antt-text session.rs). Untrusted, and free of I/O: it
 * reads a string and submits items to a `Kernel`.
 *
 * Phase A parses and scopes every block in text order, until the end or the
 * first block that cannot be read. Phase B submits the prepared items to the
 * kernel in order. The first kernel refusal is the load's error; when every
 * prepared item is admitted, the error of Phase A (if any) is.
 */

import type { Kernel, Verdict } from "../kernel/kernel.ts";
import type { Term } from "../kernel/term.ts";
import { blocks, checkCharacters, lex, lineCol, ReadError, parseError, type Span } from "./lexer.ts";
import { LineMap, Parser } from "./parser.ts";
import type { DataClause, Raw } from "./raw.ts";
import { Declared, NameEnv, Scope } from "./scope.ts";
import { buildData, buildRecord } from "./signature.ts";

export interface LoadError {
  /** `Parse`, `UnboundName`, a kernel error kind, `ResourceLimit`, … */
  readonly kind: string;
  readonly message: string;
  /** The item the error belongs to, when it belongs to one. */
  readonly definition: string | null;
  /** 1-based line, and column in characters. */
  readonly line: number;
  readonly col: number;
}

export interface LoadOutcome {
  /** The names of the admitted items, in order (a data declaration by its first sort). */
  readonly admitted: readonly string[];
  readonly error: LoadError | null;
}

interface Prepared {
  readonly name: string;
  readonly at: number;
  readonly submit: () => Verdict;
}

/** Runs `f`; its errors belong to item `name` (always, or only when they name no item). */
function inItem<T>(name: string, always: boolean, f: () => T): T {
  try {
    return f();
  } catch (e) {
    if (e instanceof ReadError) {
      if (always || e.definition === null) e.definition = name;
      throw e;
    }
    if (e instanceof RangeError) throw new ReadError("ResourceLimit", "the term is nested deeper than the reader can follow", 0, name);
    throw e;
  }
}

/** The first name of a data declaration that is taken or given twice (sorts first, then constructors). */
function nameClash(env: NameEnv, dc: DataClause): { name: string; at: Span; twice: boolean } | null {
  const seen = new Set<string>();
  const all = [
    ...dc.names.map((n) => ({ name: n.name, at: n.span, con: false })),
    ...dc.cons.map(([name, at]) => ({ name, at, con: true })),
  ];
  for (const n of all) {
    if (seen.has(n.name)) return { name: n.name, at: n.at, twice: true };
    seen.add(n.name);
    if (n.con ? env.takenForCon(n.name) : env.taken(n.name)) return { name: n.name, at: n.at, twice: false };
  }
  return null;
}

const duplicate = (name: string, at: number, definition: string): ReadError =>
  new ReadError("DuplicateDefinition", `\`${name}\` is already declared`, at, definition);

export class Session {
  readonly kernel: Kernel;

  constructor(kernel: Kernel) {
    this.kernel = kernel;
  }

  /** Loads a whole text. Admitted items stay installed even when a later one is refused. */
  load(src: string): LoadOutcome {
    const prepared: Prepared[] = [];
    let halted: ReadError | null = null;
    try {
      this.prepareAll(src, prepared);
    } catch (e) {
      if (e instanceof ReadError) halted = e;
      else if (e instanceof RangeError) halted = new ReadError("ResourceLimit", "the text is nested deeper than the reader can follow", 0);
      else throw e;
    }
    const admitted: string[] = [];
    const errorAt = (kind: string, message: string, definition: string | null, at: number): LoadError => {
      const { line, col } = lineCol(src, at);
      return { kind, message, definition, line, col };
    };
    for (const item of prepared) {
      const v = item.submit();
      if (!v.ok) return { admitted, error: errorAt(v.kind, v.message, item.name, item.at) };
      admitted.push(item.name);
    }
    const error = halted === null ? null : errorAt(halted.kind, halted.message, halted.definition, halted.at);
    return { admitted, error };
  }

  private prepareAll(src: string, prepared: Prepared[]): void {
    checkCharacters(src);
    const kernel = this.kernel;
    const maxSteps = kernel.globals.stepLimit;
    const declared = new Declared();
    const env = new NameEnv(kernel.globals, declared);
    const lines = new LineMap(src);
    const bs = blocks(src);
    const first = bs[0]?.start ?? src.length;
    const stray = lex(src, 0, first)[0];
    if (stray !== undefined) {
      throw parseError(stray[1].start, "this belongs to no declaration: a declaration starts at the beginning of a line, with no space or comment before it");
    }
    let pending: { name: string; levelParams: readonly string[]; type: Raw; span: Span } | null = null;
    for (const b of bs) {
      const clause = Parser.clause(src, lines, b.start, b.end);
      if (clause.c !== "Def" && pending !== null) {
        throw parseError(pending.span.start, `the type signature of \`${pending.name}\` must be followed by its definition \`${pending.name} = …\``);
      }
      switch (clause.c) {
        case "Data": {
          const dc = clause.data;
          const name = dc.names[0]?.name ?? "";
          const clash = nameClash(env, dc);
          if (clash !== null) {
            const message = clash.twice
              ? `the declaration gives the name \`${clash.name}\` twice: its sorts and constructors take distinct names`
              : `\`${clash.name}\` is already declared`;
            throw new ReadError("DuplicateDefinition", message, clash.at.start, name);
          }
          const decl = inItem(name, false, () => buildData(env, dc, maxSteps));
          for (const s of decl.sorts) declared.insertSort(s.name, name);
          for (const c of decl.cons) {
            const sortName = decl.sorts[c.sort]?.name ?? name;
            declared.insertCon(c.name, { name: c.name, arity: c.fields.length, dims: c.dims.length, sortName, sortIndex: c.sort, declName: name });
          }
          prepared.push({ name, at: dc.names[0]?.span.start ?? dc.span.start, submit: () => kernel.addData(decl) });
          break;
        }
        case "Record": {
          const dc = clause.data;
          const name = dc.names[0]?.name ?? "";
          const at = dc.names[0]?.span.start ?? dc.span.start;
          const decl = inItem(name, false, () => buildRecord(env, dc, maxSteps));
          if (env.taken(name)) throw duplicate(name, at, name);
          declared.insert(name, "record");
          prepared.push({ name, at, submit: () => kernel.addRecord(decl) });
          break;
        }
        case "Sig":
          pending = { name: clause.name, levelParams: clause.levelParams, type: clause.type, span: clause.span };
          break;
        case "Axiom": {
          const { name, levelParams } = clause;
          const type = inItem(name, true, () => new Scope(env, levelParams, { maxSteps }).term(clause.type));
          if (env.taken(name)) throw duplicate(name, clause.nameSpan.start, name);
          declared.insert(name, "def");
          prepared.push({ name, at: clause.nameSpan.start, submit: () => kernel.addAxiom({ name, levelParams, type }) });
          break;
        }
        case "Sealed": {
          const { name, levelParams } = clause;
          const type = inItem(name, true, () => new Scope(env, levelParams, { maxSteps }).term(clause.type));
          if (env.taken(name)) throw duplicate(name, clause.nameSpan.start, name);
          declared.insert(name, "def");
          prepared.push({ name, at: clause.nameSpan.start, submit: () => kernel.addSealed({ name, levelParams, type }) });
          break;
        }
        case "Symbol": {
          const { name, bound: raw } = clause;
          const bound: Term = raw === null ? { tag: "CofTop" } : inItem(name, true, () => new Scope(env, [], { maxSteps }).term(raw));
          if (env.taken(name)) throw duplicate(name, clause.nameSpan.start, name);
          declared.insert(name, "def");
          prepared.push({ name, at: clause.nameSpan.start, submit: () => kernel.addSymbol({ name, bound }) });
          break;
        }
        case "Def": {
          const sig = pending;
          pending = null;
          if (sig === null) {
            throw parseError(clause.span.start, `\`${clause.name} = …\` without a preceding type signature \`${clause.name} : …\` (every definition is annotated)`);
          }
          if (sig.name !== clause.name) {
            throw parseError(clause.span.start, `expected the definition of \`${sig.name}\` after its type signature, found one for \`${clause.name}\``);
          }
          const { name, levelParams } = sig;
          const { type, body } = inItem(name, true, () => {
            const scope = new Scope(env, levelParams, { maxSteps });
            const type = scope.term(sig.type);
            return { type, body: scope.term(clause.body) };
          });
          if (env.taken(name)) throw duplicate(name, sig.span.start, name);
          declared.insert(name, "def");
          prepared.push({ name, at: sig.span.start, submit: () => kernel.addDefinition({ name, levelParams, type, body }) });
          break;
        }
      }
    }
    if (pending !== null) {
      throw parseError(pending.span.start, `the type signature of \`${pending.name}\` is not followed by its definition \`${pending.name} = …\``);
    }
  }
}

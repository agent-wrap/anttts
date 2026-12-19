/**
 * The laws of test/soundness/laws/laws.ts on a fixed sample of the accepted
 * fixtures (every tenth one, seed 1). The whole corpus and the std export
 * run from the command line: `bun run soundness:laws` and `bun run soundness:laws-std`.
 */

import { describe, expect, test } from "bun:test";
import { existsSync } from "node:fs";
import { join, resolve } from "node:path";
import type { Term } from "../../../src/kernel/term.ts";
import { canon, onFixtures, subst, table } from "./laws.ts";

const ANTT_REPO = resolve(process.env["ANTT_REPO"] ?? join(import.meta.dir, "..", "..", "..", "..", "rattle", "antt"));
const ROOT = process.env["ANTT_FIXTURES"] ?? join(ANTT_REPO, "fixtures");

describe("the law harness's own term functions", () => {
  test("subst replaces index 0 and lowers the free variables above it", () => {
    const x: Term = { tag: "Def", name: "a", levels: [] };
    // λy. y x₀ x₁   (under the λ, x₀ is index 1 and x₁ index 2)
    const t: Term = { tag: "Lam", name: "y", body: { tag: "App", fn: { tag: "App", fn: { tag: "Var", index: 0 }, arg: { tag: "Var", index: 1 } }, arg: { tag: "Var", index: 2 } } };
    expect(subst(t, x)).toEqual({ tag: "Lam", name: "y", body: { tag: "App", fn: { tag: "App", fn: { tag: "Var", index: 0 }, arg: x }, arg: { tag: "Var", index: 1 } } });
  });

  test("canon forgets binder names and keeps field names", () => {
    const a: Term = { tag: "Lam", name: "x", body: { tag: "Proj", term: { tag: "Var", index: 0 }, field: "f" } };
    const b: Term = { tag: "Lam", name: "y", body: { tag: "Proj", term: { tag: "Var", index: 0 }, field: "f" } };
    const c: Term = { tag: "Lam", name: "x", body: { tag: "Proj", term: { tag: "Var", index: 0 }, field: "g" } };
    expect(canon(a)).toBe(canon(b));
    expect(canon(a)).not.toBe(canon(c));
    const r1: Term = { tag: "RecTy", fields: [{ name: "f", type: { tag: "I" } }] };
    const r2: Term = { tag: "RecTy", fields: [{ name: "g", type: { tag: "I" } }] };
    expect(canon(r1)).not.toBe(canon(r2));
  });
});

describe.skipIf(!existsSync(ROOT))("laws on a sample of the accepted fixtures", () => {
  test("no law is violated", () => {
    // A smaller budget than the command line's (2,000,000): an instance at the limit is undecided, not a
    // pass, and the sample stays near 10 s (ALongComparisonDiffersAtItsEndTwin alone takes a minute at 2,000,000).
    const { laws, files } = onFixtures({ seed: 1, budget: 200_000, pool: 30, maxFiles: 110 });
    const report = `${files} fixtures\n${table(laws)}\n${laws.violations.slice(0, 10).map((v) => `${v.law} in ${v.where}: ${v.detail.slice(0, 400)}`).join("\n")}`;
    const decided = [...laws.counts.values()].reduce((a, c) => a + c.decided, 0);
    expect(decided).toBeGreaterThan(10_000);
    if (laws.violations.length > 0) console.log(report);
    expect(laws.violations.length).toBe(0);
  }, 300_000);
});

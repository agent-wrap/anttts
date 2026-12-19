import { expect, test } from "bun:test";
import "../src/kernel/kernel.ts";
import { Branch } from "../src/kernel/cof.ts";
import { force } from "../src/kernel/eval.ts";
import { Globals } from "../src/kernel/globals.ts";
import { dimSubst } from "../src/kernel/subst.ts";
import { INTERVAL, variable, type Val } from "../src/kernel/value.ts";

// i, z : 𝕀 and A : Type 0, a c : A as variables; v = hcom 0 z A [i = 0 ↦ _. a] c
const TYPE0: Val = { tag: "Type", level: { base: 0, terms: [] } };
const i = variable(0, INTERVAL);
const z = variable(1, INTERVAL);
const A = variable(2, TYPE0);
const a = variable(3, A);
const c = variable(4, A);
const stuck = (): Val => ({
  tag: "Neu",
  head: { tag: "HCom", r: { tag: "I0" }, s: z, type: A, tubes: [{ cof: { tag: "CofEq", left: i, right: { tag: "I0" } }, name: "_", body: () => a }], cap: c, memo: { branch: null } },
  spine: [],
});
const atI0 = Branch.EMPTY.equate("v0", "0");
if (atI0 === null) throw new Error("i = 0 is consistent");

// v[1/z] = hcom 0 1 A [i = 0 ↦ _. a] c, which is a under i = 0 and stuck elsewhere
const isA = (x: Val): boolean => x.tag === "Neu" && x.head.tag === "Var" && x.head.level === 3 && x.spine.length === 0;
const isHCom = (x: Val): boolean => x.tag === "Neu" && x.head.tag === "HCom";

test("a substitution read under i = 0 and then with no face gives each branch its own value", () => {
  const g = new Globals(1_000_000);
  const v = stuck();
  const sub = dimSubst(g, z, { tag: "I1" });
  expect(isA(force(g.withBranch(atI0, () => sub.val(v))))).toBe(true);
  expect(isHCom(force(sub.val(v)))).toBe(true);
});

test("a substitution read with no face and then under i = 0 gives each branch its own value", () => {
  const g = new Globals(1_000_000);
  const v = stuck();
  const sub = dimSubst(g, z, { tag: "I1" });
  expect(isHCom(force(sub.val(v)))).toBe(true);
  expect(isA(force(g.withBranch(atI0, () => sub.val(v))))).toBe(true);
});

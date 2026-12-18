/**
 * The built-in definitions Fiber, IsContr and Equiv (theory-universe.md;
 * docs/kernel/universe.md), which V types and their Kan operations read.
 * They are the definitions `Prim.Fiber`, `Prim.IsContr` and `Prim.Equiv`,
 * each at one level parameter ℓ, and they unfold like any definition:
 *
 *   Fiber {ℓ} A B f b = {0 : A; 1 : Path B (f 0) b}
 *   IsContr {ℓ} C     = {0 : C; 1 : (c' : C) → Path C c' 0}
 *   Equiv {ℓ} A B     = {0 : A → B; 1 : (b : B) → IsContr (Fiber A B 0 b)}
 *
 * No text may declare these names (globals.ts KERNEL_NAMES), so they are
 * installed here, without the door's checks; test/kernel.test.ts checks them.
 */

import type { Globals } from "./globals.ts";
import { levelParam } from "./level.ts";
import { app, def, lam, pi, type, v, type Term } from "./term.ts";

const L = levelParam(0);
const U = type(L);

/** Path A x y, the extension type ⟨i⟩ A [i = 0 ↦ x | i = 1 ↦ y]; A, x and y are read under i. */
const path = (family: Term, x: Term, y: Term): Term => ({
  tag: "Ext",
  names: ["i"],
  family,
  faces: [
    { cof: { tag: "CofEq", left: v(0), right: { tag: "I0" } }, body: x },
    { cof: { tag: "CofEq", left: v(0), right: { tag: "I1" } }, body: y },
  ],
});

const record = (zero: Term, one: Term): Term => ({ tag: "RecTy", fields: [{ name: "0", type: zero }, { name: "1", type: one }] });

export const PRELUDE: readonly { readonly name: string; readonly type: Term; readonly body: Term }[] = [
  {
    // Π (A B : U) (f : A → B) (b : B). U
    name: "Prim.Fiber",
    type: pi("A", U, pi("B", U, pi("f", pi("_", v(1), v(1)), pi("b", v(1), U)))),
    // under A B f b a, then i: B = 4, f = 3, b = 2, a = 1
    body: lam("A", lam("B", lam("f", lam("b", record(v(3), path(v(4), app(v(3), v(1)), v(2))))))),
  },
  {
    name: "Prim.IsContr",
    type: pi("C", U, U),
    // under C c c', then i: C = 3, c = 2, c' = 1
    body: lam("C", record(v(0), pi("c'", v(1), path(v(3), v(1), v(2))))),
  },
  {
    name: "Prim.Equiv",
    type: pi("A", U, pi("B", U, U)),
    // under A B f b: A = 3, B = 2, f = 1, b = 0
    body: lam("A", lam("B", record(pi("_", v(1), v(1)), pi("b", v(1), app(def("Prim.IsContr", [L]), app(def("Prim.Fiber", [L]), v(3), v(2), v(1), v(0))))))),
  },
];

/** Installs the built-ins in an empty table. */
export function installPrelude(g: Globals): void {
  for (const d of PRELUDE) {
    g.add({ kind: "def", name: d.name, levelParams: ["ℓ"], type: d.type, body: d.body, sealed: false, order: g.nextOrder() });
  }
}

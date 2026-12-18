import { type Type, base, arrow, bvar, lam, app, check, showT } from "./ch03.ts";

const A = base("A");
const B = base("B");
const C = base("C");

// compose = λ f g x. f (g x). Write a type for it with A, B and C,
// so that g goes from A to B and f from B to C.
const compose = lam("f", lam("g", lam("x", app(bvar(2), app(bvar(1), bvar(0))))));
const type: Type = arrow(arrow(B, C), arrow(A, B), A, C);

try {
  check([], compose, type);
  console.log(`✓ compose : ${showT(type)}`);
} catch (err) {
  console.log(`✗ ${err instanceof Error ? err.message : err}`);
}

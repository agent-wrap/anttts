import { Lam, lvl, v, app, arrow, c, elim } from "./terms.ts";
import { addDef, normalize, fuel } from "./kernel2.ts";
import { N, zero, num, toNumber } from "./nat.ts";

// pred: zero for zero, k for suc k. It never uses its ih.
addDef("pred", arrow(N, N), Lam("n", app(elim("ℕ", lvl(0)), Lam("_", N), zero, Lam("k ih", v("k")), v("n"))));

for (const n of [1, 10, 100]) {
  const result = normalize(app(c("pred"), num(n)));
  console.log(`pred ${String(n).padEnd(3)} = ${String(toNumber(result)).padEnd(3)} in ${fuel.budget - fuel.left} steps`);
}

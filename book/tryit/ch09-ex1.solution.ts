import { type Term, Lam, lvl, v, app, arrow, c, elim, show, Refusal } from "./terms.ts";
import { addDef, normalize } from "./kernel2.ts";
import { N, zero, suc, num } from "./nat.ts";

// double n = n + n, by walking down n once: double zero is zero, and
// double (suc k) is two more than double k. Fill in the method for suc.
const double: Term = Lam("n", app(elim("ℕ", lvl(0)), Lam("_", N), zero, Lam("k ih", suc(suc(v("ih")))), v("n")));

try {
  addDef("double", arrow(N, N), double);
  const got = show(normalize(app(c("double"), num(3))));
  console.log(`${got === show(num(6)) ? "✓" : "✗"} double 3 = ${got}`);
} catch (err) {
  if (!(err instanceof Refusal)) throw err;
  console.log(`✗ ${err.message}`);
}
void suc;

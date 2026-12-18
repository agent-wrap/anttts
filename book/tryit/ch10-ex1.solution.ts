import { Pi, Lam, lvl, v, app, elim, Refusal } from "./terms.ts";
import { addDef } from "./kernel2.ts";
import { N, suc } from "./nat.ts";
import { add } from "./add.ts";
import { Id, refl, cong } from "./eq.ts";

// m + suc n = suc (m + n), by induction on m. The zero case computes.
// Write the suc case: from ih : k + suc n = suc (k + n), prove
// suc k + suc n = suc (suc k + n). Both sides compute one step first.
const statement = Pi("m", N, Pi("n", N, Id(N, add(v("m"), suc(v("n"))), suc(add(v("m"), v("n"))))));
const motive = Lam("k", Id(N, add(v("k"), suc(v("n"))), suc(add(v("k"), v("n")))));
const step = Lam("k ih", cong(N, N, Lam("x", suc(v("x"))), add(v("k"), suc(v("n"))), suc(add(v("k"), v("n"))), v("ih")));
const proof = Lam("m n", app(elim("ℕ", lvl(0)), motive, refl, step, v("m")));

try {
  addDef("add-suc", statement, proof);
  console.log("✓ m + suc n = suc (m + n)");
} catch (err) {
  if (!(err instanceof Refusal)) throw err;
  console.log(`✗ ${err.message}`);
}

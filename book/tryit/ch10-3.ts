import { Pi, Lam, lvl, v, app, elim, attempt } from "./terms.ts";
import { addDef } from "./kernel2.ts";
import { N, zero, suc } from "./nat.ts";
import { add } from "./add.ts";
import { Id, refl, cong } from "./eq.ts";

// n + 0 = n, for every n, by induction on n.
//   zero:    0 + 0 = 0 computes. refl.
//   suc k:   (suc k) + 0 computes to suc (k + 0). The hypothesis says
//            k + 0 = k, and cong suc turns it into suc (k + 0) = suc k.
const statement = Pi("n", N, Id(N, add(v("n"), zero), v("n")));
const motive = Lam("k", Id(N, add(v("k"), zero), v("k")));
const step = Lam("k ih", cong(N, N, Lam("m", suc(v("m"))), add(v("k"), zero), v("k"), v("ih")));
const proof = Lam("n", app(elim("ℕ", lvl(0)), motive, refl, step, v("n")));

attempt("n + 0 = n", () => addDef("add-zero", statement, proof));

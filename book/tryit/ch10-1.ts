import { Pi, Lam, v, the, attempt } from "./terms.ts";
import { typeOf } from "./kernel2.ts";
import { N, zero, num } from "./nat.ts";
import { add } from "./add.ts";
import { Id, refl } from "./eq.ts";

attempt("2 + 2 = 4", () => typeOf(the(Id(N, add(num(2), num(2)), num(4)), refl)));
attempt("2 + 2 = 5", () => typeOf(the(Id(N, add(num(2), num(2)), num(5)), refl)));

// For every n at once. One of these holds by computation.
attempt("0 + n = n", () => typeOf(the(Pi("n", N, Id(N, add(zero, v("n")), v("n"))), Lam("n", refl))));
attempt("n + 0 = n", () => typeOf(the(Pi("n", N, Id(N, add(v("n"), zero), v("n"))), Lam("n", refl))));

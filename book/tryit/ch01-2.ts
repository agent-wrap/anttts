import { type Expr, v, lam, app, show, freeVars } from "./ch01.ts";

const free = (e: Expr): void => console.log(`${show(e).padEnd(18)} free: ${[...freeVars(e)].join(", ") || "none"}`);

free(lam("x", v("x")));
free(lam("x", v("y")));
free(lam("x", lam("y", app(v("x"), v("y"), v("z")))));
free(app(lam("x", v("x")), v("x")));

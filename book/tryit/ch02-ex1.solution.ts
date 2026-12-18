import { type Expr, bvar, lam, app, show } from "./ch02.ts";

// Translate by counting binders outward from each variable.
// Each 9 is a placeholder for the right index.
const first: Expr = lam(lam(bvar(1))); // λ x y. x
const s: Expr = lam(lam(lam(app(bvar(2), bvar(0), app(bvar(1), bvar(0)))))); // λ x y z. x z (y z)

const check = (got: Expr, want: string): void => console.log(`${show(got) === want ? "✓" : "✗"} ${show(got)}`);
check(first, "λ. λ. #1");
check(s, "λ. λ. λ. #2 #0 (#1 #0)");

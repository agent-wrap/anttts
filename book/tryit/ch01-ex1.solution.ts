import { type Expr, v, lam, app, show } from "./ch01.ts";

// Build these two terms. A function of two arguments is a function
// that returns a function, and `f a b` is app(f, a, b).
const constant: Expr = lam("x", lam("y", v("x"))); // λ x y. x
const twice: Expr = lam("f", lam("x", app(v("f"), app(v("f"), v("x"))))); // λ f x. f (f x)

const check = (got: Expr, want: string): void => console.log(`${show(got) === want ? "✓" : "✗"} ${show(got)}`);
check(constant, "λ x y. x");
check(twice, "λ f x. f (f x)");

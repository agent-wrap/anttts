import { bvar, lam, app, show } from "./ch02.ts";

// λ x y. x y
console.log(show(lam(lam(app(bvar(1), bvar(0))))));

// Chapter 1's collision. zero is λ f x. x, and false is λ x y. y.
const zero = lam(lam(bvar(0)));
const no = lam(lam(bvar(0)));
console.log(`zero: ${show(zero)}   false: ${show(no)}`);
console.log(`same tree: ${JSON.stringify(zero) === JSON.stringify(no)}`);

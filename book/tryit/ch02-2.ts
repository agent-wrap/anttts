import { bvar, free, lam, app, show, shift } from "./ch02.ts";

// `g #0`: the #0 points one binder OUT of this term.
const open = app(free("g"), bvar(0));
console.log(`${show(open).padEnd(10)} shifted:  ${show(shift(open, 1))}`);

// `λ. #0 #1`: #0 is the term's own binder, #1 points out.
const mixed = lam(app(bvar(0), bvar(1)));
console.log(`${show(mixed).padEnd(10)} shifted:  ${show(shift(mixed, 1))}`);

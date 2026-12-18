import { bvar, free, lam, app, normalize } from "./ch02.ts";

const id = lam(bvar(0)); //                  λ x. x
const k = lam(lam(bvar(1))); //              λ x y. x
const w = lam(app(bvar(0), bvar(0))); //     λ x. x x

console.log(normalize(app(id, free("a"))));
console.log(normalize(app(k, free("a"), free("b"))));
console.log(normalize(app(w, w)));

import { v, lam, app, show } from "./ch01.ts";

// λ x. f x
const t = lam("x", app(v("f"), v("x")));
console.log(show(t));
console.log(JSON.stringify(t));

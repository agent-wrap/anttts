import { Antt } from "./antt.ts";
import { bool, notEquiv, someEquiv } from "./univ.ts";

const k = new Antt();
k.load(bool + notEquiv + someEquiv);

k.load(`
p : Bool
p = vproj 0 Bool Bool notEquiv true

q : Bool
q = vproj 1 Bool Bool notEquiv true

r : B
r = vproj 0 A B e a

s : B
s = vproj 1 A B e b
`);

// Predict the normal form of each definition, as the kernel prints it.
const predictions: Record<string, string> = {
  p: "false", // at 0, vproj applies the equivalence: not true
  q: "true", // at 1, vproj is the identity
  r: "e.0 a", // the same rule, with nothing known about e
  s: "b",
};

for (const [name, guess] of Object.entries(predictions)) {
  const mark = k.normal(name) === guess ? "✓" : "✗";
  console.log(`${mark} ${name}: ${guess}`);
}

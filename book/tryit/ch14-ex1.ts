import { Antt } from "./antt.ts";
import { bool, notEquiv } from "./univ.ts";

const k = new Antt();
k.load(bool + notEquiv);

k.load(`
uaNot : Path (Type 0) Bool Bool
uaNot = ⟨x⟩ V x Bool Bool notEquiv

one : Bool
one = coe 0 1 (x. uaNot @ x) true

two : Bool
two = coe 0 1 (x. uaNot @ x) (coe 0 1 (x. uaNot @ x) true)

none : Bool
none = coe 0 0 (x. uaNot @ x) true
`);

// Predict the normal form of each definition: "true" or "false".
const predictions: Record<string, string> = {
  one: "TODO",
  two: "TODO",
  none: "TODO",
};

for (const [name, guess] of Object.entries(predictions)) {
  const mark = k.normal(name) === guess ? "✓" : "✗";
  console.log(`${mark} ${name}: ${guess}`);
}

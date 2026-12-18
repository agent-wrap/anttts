import { type Cof, type Val, variable, I, sameDim } from "./kernel4.ts";

// Does φ hold, for a dimension nothing is known about? Write the ∨
// case. Remember: i = 0 ∨ i = 1 is true at 0 and at 1, and 𝕀 has
// more points than its two ends.
function holdsHere(phi: Cof): boolean {
  switch (phi.tag) {
    case "top":
      return true;
    case "bot":
      return false;
    case "eq":
      return sameDim(phi.r, phi.s);
    case "and":
      return holdsHere(phi.a) && holdsHere(phi.b);
    case "or":
      return holdsHere(phi.a) || holdsHere(phi.b);
  }
}

const i = variable(0, I), j = variable(1, I);
const end = (e: 0 | 1): Val => ({ tag: "end", end: e });
const eq = (r: Val, s: Val): Cof => ({ tag: "eq", r, s });
const or = (a: Cof, b: Cof): Cof => ({ tag: "or", a, b });

const cases: [string, Cof, boolean][] = [
  ["i = i ∨ ⊥", or(eq(i, i), { tag: "bot" }), true],
  ["0 = 1 ∨ ⊤", or(eq(end(0), end(1)), { tag: "top" }), true],
  ["i = 0 ∨ i = 1", or(eq(i, end(0)), eq(i, end(1))), false],
  ["i = j ∨ j = 0", or(eq(i, j), eq(j, end(0))), false],
];
for (const [label, phi, want] of cases) {
  const got = holdsHere(phi);
  console.log(got === want ? `✓ ${label}: ${got}` : `✗ ${label}: ${got}, want ${want}`);
}

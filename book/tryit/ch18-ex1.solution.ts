import { check } from "./fixture.ts";

// Write a fixture that the kernel accepts. Line 2 names a definition,
// and `sidecar` is that definition's normal form, as the kernel prints it.
const mine = `-- expect: accept
-- nf: twice

data Bool : Type 0 where
  true  : Bool
  false : Bool

not : Bool → Bool
not = λ b. elim Bool {0} (λ _. Bool) false true b

twice : Bool
twice = not (not true)
`;
const sidecar = "true";

check("my accept fixture", mine, sidecar);

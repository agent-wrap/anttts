import { check } from "./fixture.ts";

// Write a fixture that the kernel refuses with BoundaryMismatch, in the
// definition named claim. Line 1 is given; write the rest.
const mine = `-- expect: reject [BoundaryMismatch] claim

data Bool : Type 0 where
  true  : Bool
  false : Bool

-- ⟨_⟩ true starts at true, but it does not end at false.
claim : Path Bool true false
claim = ⟨_⟩ true
`;

check("my reject fixture", mine);

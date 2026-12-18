import { check } from "./fixture.ts";

// Write a fixture that the kernel refuses with BoundaryMismatch, in the
// definition named claim. Line 1 is given; write the rest.
const mine = `-- expect: reject [BoundaryMismatch] claim

TODO
`;

check("my reject fixture", mine);

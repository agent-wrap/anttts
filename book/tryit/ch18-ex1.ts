import { check } from "./fixture.ts";

// Write a fixture that the kernel accepts. Line 2 names a definition,
// and `sidecar` is that definition's normal form, as the kernel prints it.
const mine = `-- expect: accept
-- nf: TODO

TODO
`;
const sidecar = "TODO";

check("my accept fixture", mine, sidecar);

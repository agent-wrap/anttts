import { check } from "./fixture.ts";
import { fixtures } from "./fixtures.ts";

const vinImage = fixtures.find((f) => f.path.endsWith("VinImage.core.antt"))?.text ?? "";
const body = vinImage.split("\n").slice(1).join("\n");

// The right kind is not enough: the refusal must be in the named definition.
check("right kind, other definition", `-- expect: reject [BoundaryMismatch] other\n${body}`);

// A refusal of another kind tested nothing that the fixture argues.
check("other kind", `-- expect: reject [TypeMismatch] bad\n${body}`);

// An accept fixture that admits nothing passes nothing.
check("nothing to accept", "-- expect: accept\n-- only a comment\n");

// A normal form must match its sidecar byte for byte.
const kan = fixtures.find((f) => f.path.endsWith("KanIdentities.core.antt"));
check("wrong sidecar", kan?.text ?? "", "λ A. λ i. λ a. a");

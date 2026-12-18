import { Antt } from "./antt.ts";

// For each declaration, predict what the kernel says: "admitted", or
// the kind of its refusal ("InvalidSignature" or "BoundaryMismatch").
const predictions: Record<string, string> = {
  C: "InvalidSignature", // 0 = 0 always holds
  D: "InvalidSignature", // i = 0 is given twice, once turned around
  E: "BoundaryMismatch", // at i = j = 1 the faces say a and b
  J: "admitted", // one end free is a boundary too
};

const declarations: Record<string, string> = {
  C: `
data C : Type 0 where
  pt : C
  l  : (i : 𝕀) → C [0 = 0 ↦ pt]
`,
  D: `
data D : Type 0 where
  pt : D
  l  : (i : 𝕀) → D [i = 0 ↦ pt | 0 = i ↦ pt]
`,
  E: `
data E : Type 0 where
  a : E
  b : E
  s : (i j : 𝕀) → E [i = j ↦ a | j = 1 ↦ b]
`,
  J: `
data J : Type 0 where
  pt   : J
  half : (i : 𝕀) → J [i = 0 ↦ pt]
`,
};

for (const [name, src] of Object.entries(declarations)) {
  const got = new Antt().verdict(src);
  const mark = got === predictions[name] ? "✓" : "✗";
  console.log(`${mark} ${name}: ${predictions[name]}`);
}

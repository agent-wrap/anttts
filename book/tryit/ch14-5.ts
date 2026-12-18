import { Antt } from "./antt.ts";
import { someEquiv } from "./univ.ts";

const k = new Antt();
k.load(someEquiv);

k.load(`
ua : Path (Type 0) A B
ua = ⟨i⟩ V i A B e

there : B
there = coe 0 1 (x. ua @ x) a

halfway : (j : 𝕀) → V j A B e
halfway = λ (j : 𝕀). coe 0 j (x. ua @ x) a

back : A
back = coe 1 0 (x. ua @ x) b
`);
k.nf("there");
k.nf("halfway");
k.nf("back");

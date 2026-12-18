import { check, header } from "./fixture.ts";
import { fixtures } from "./fixtures.ts";

// Line 1 of a fixture says what the kernel must answer.
const russell = fixtures.find((f) => f.path.endsWith("Russell.core.antt"))?.text ?? "";
console.log(russell.split("\n")[0]);
console.log(JSON.stringify(header(russell)));

// Run each fixture in a fresh kernel and compare.
let pass = 0;
for (const f of fixtures) {
  if (check(f.path, f.text, f.nf)) pass++;
}
console.log(`${pass}/${fixtures.length} give the verdict that line 1 expects`);

/**
 * Loads a file that `antt-export` wrote into a fresh kernel and says how far
 * it got.
 *
 *   bun run test/load-export.ts FILE [--hex] [--step-limit=N]
 *
 * --hex reads the file as hexadecimal text, as tests/vectors.file.txt is.
 */

import { readExport } from "../src/export/file.ts";
import { readExportFile, readHexFile } from "../src/export/host.ts";
import { loadExport } from "../src/export/load.ts";
import { FormatError } from "../src/export/bytes.ts";
import { Kernel } from "../src/kernel/kernel.ts";

const args = process.argv.slice(2);
const path = args.find((a) => !a.startsWith("--"));
if (path === undefined) {
  console.log("usage: bun run test/load-export.ts FILE [--hex] [--step-limit=N]");
  process.exit(2);
}
const stepArg = args.find((a) => a.startsWith("--step-limit="));
const kernel = new Kernel(stepArg === undefined ? {} : { stepLimit: Number(stepArg.slice("--step-limit=".length)) });

const t0 = performance.now();
const bytes = args.includes("--hex") ? readHexFile(path) : readExportFile(path);
let file;
try {
  file = readExport(bytes);
} catch (e) {
  if (!(e instanceof FormatError)) throw e;
  console.log(`refused while reading: ${e.message}`);
  process.exit(1);
}
const t1 = performance.now();
console.log(`header: build ${JSON.stringify(file.header.build)}; clean ${file.header.clean}; ${file.header.count} items`);
const how = file.header.how.split("\n");
console.log(`how: ${how[0]}${how.length > 1 ? ` (and ${how.length - 1} more lines)` : ""}`);
const assumed = file.items.filter((it) => it.admission === 2).map((it) => it.name);
const trusted = file.items.filter((it) => it.admission === 3).map((it) => it.name);
console.log(`read in ${(t1 - t0).toFixed(0)} ms: every digest matches; ${file.backReferences} back-references; assumed: ${assumed.join(", ") || "none"}; on trust: ${trusted.length}`);

const result = loadExport(kernel, file);
const t2 = performance.now();
console.log(`loaded in ${(t2 - t1).toFixed(0)} ms: ${result.builtins.length} built-ins equal to this kernel's, ${result.helpers.length} Kan helpers checked, ${result.admitted.length} items admitted`);
if (result.error !== null) {
  console.log(`stopped at item ${result.error.number} \`${result.error.item}\`: ${result.error.kind}: ${result.error.message}`);
  process.exit(1);
}
console.log("every item is admitted");

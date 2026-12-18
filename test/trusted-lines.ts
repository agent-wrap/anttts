/**
 * Counts the lines of the trusted core, src/kernel/, and checks the borders
 * that the de Bruijn criterion and the book rely on:
 *
 * - src/kernel/ imports only its own files;
 * - src/text/ and src/export/ import only their own files and src/kernel/;
 * - none of them uses Node or Bun APIs, so a browser can bundle them; the
 *   one exception is src/export/host.ts, which reads files.
 *
 *   bun run test/trusted-lines.ts
 */

import { readdirSync, readFileSync } from "node:fs";
import { join } from "node:path";

const ROOT = join(import.meta.dir, "..");
const problems: string[] = [];
const HOST = /\b(?:process|Bun|Deno|require|__dirname|__filename|Buffer)\b|from\s+"node:|import\s*\(\s*"node:/;

interface Count {
  file: string;
  lines: number;
  code: number;
}

function examine(dir: string, allowed: RegExp, host: ReadonlySet<string> = new Set()): Count[] {
  const out: Count[] = [];
  for (const name of readdirSync(join(ROOT, dir)).sort()) {
    if (!name.endsWith(".ts")) continue;
    const file = `${dir}/${name}`;
    const text = readFileSync(join(ROOT, file), "utf8");
    let code = 0;
    let inBlock = false;
    text.split("\n").forEach((raw, k) => {
      const line = raw.trim();
      if (inBlock) {
        if (line.includes("*/")) inBlock = false;
        return;
      }
      if (line.startsWith("/*")) {
        inBlock = !line.includes("*/");
        return;
      }
      if (line === "" || line.startsWith("//")) return;
      code += 1;
      const imported = /^(?:import|export)\b.*\bfrom\s+"([^"]+)"/.exec(line)?.[1];
      if (imported !== undefined && !allowed.test(imported)) problems.push(`${file}:${k + 1} imports ${imported}`);
      if (!host.has(name) && HOST.test(raw.replace(/\/\/.*$/, "").replace(/"[^"]*"|`[^`]*`/g, '""'))) problems.push(`${file}:${k + 1} uses a host API: ${line}`);
    });
    out.push({ file, lines: text.split("\n").length, code });
  }
  return out;
}

const kernel = examine("src/kernel", /^\.\/[a-z]+\.ts$/);
const reader = examine("src/text", /^(?:\.\/[a-z]+\.ts|\.\.\/kernel\/[a-z]+\.ts)$/);
const exporter = examine("src/export", /^(?:\.\/[a-z0-9]+\.ts|\.\.\/kernel\/[a-z]+\.ts|node:fs)$/, new Set(["host.ts"]));

const show = (title: string, counts: Count[]): void => {
  console.log(`${title}`);
  for (const c of counts) console.log(`  ${c.file.padEnd(26)} ${String(c.code).padStart(5)} code lines  (${c.lines} lines)`);
  const code = counts.reduce((s, c) => s + c.code, 0);
  const lines = counts.reduce((s, c) => s + c.lines, 0);
  console.log(`  ${"total".padEnd(26)} ${String(code).padStart(5)} code lines  (${lines} lines)\n`);
};
show("trusted: src/kernel/", kernel);
show("untrusted reader: src/text/", reader);
show("untrusted export reader: src/export/ (host.ts alone reads files)", exporter);
for (const p of problems) console.log(`  ${p}`);
process.exit(problems.length === 0 ? 0 : 1);

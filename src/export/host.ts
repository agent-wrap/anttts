/**
 * The one module of src/export/ that uses a host API: it reads a file from
 * disk. Everything else in src/export/ takes bytes, so a browser can use it
 * with bytes it fetched.
 */

import { readFileSync } from "node:fs";
import type { Kernel } from "../kernel/kernel.ts";
import { loadExportBytes, type LoadResult } from "./load.ts";
import { fromHex } from "./sha256.ts";

/** The bytes of a file that `antt-export` wrote. */
export function readExportFile(path: string): Uint8Array {
  return new Uint8Array(readFileSync(path));
}

/** The bytes of a file in hexadecimal text, as `tests/vectors.file.txt` holds them. */
export function readHexFile(path: string): Uint8Array {
  return fromHex(readFileSync(path, "utf8"));
}

/** Reads a file of a session and loads it into `kernel`. */
export function loadExportFile(kernel: Kernel, path: string): LoadResult {
  return loadExportBytes(kernel, readExportFile(path));
}

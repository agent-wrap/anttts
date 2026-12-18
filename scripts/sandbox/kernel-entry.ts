/**
 * What the sandbox gives a snippet that imports from src/: the real
 * kernel, as one browser bundle (book/sandbox/antt-kernel.js). The
 * loader ignores which src/ file was named and hands over this whole
 * namespace, so every name a chapter imports must be exported here.
 */
import { Kernel } from "../../src/kernel/kernel.ts";
import { normalForm, printTerm } from "../../src/text/normal.ts";
import { Session } from "../../src/text/session.ts";

(globalThis as { ANTT?: unknown }).ANTT = { Kernel, Session, normalForm, printTerm };

/**
 * What the sandbox gives a snippet that imports from src/: the real
 * kernel, as one browser bundle (book/sandbox/antt-kernel.js). The
 * loader ignores which src/ file was named and hands over this whole
 * namespace, so every name a chapter imports must be exported here.
 *
 * The kernel in src/ is not written yet. Until it is, the namespace is
 * empty, and no chapter imports from src/.
 */
(globalThis as { ANTT?: unknown }).ANTT = {};

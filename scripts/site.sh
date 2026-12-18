#!/usr/bin/env bash
# Run mdBook for the book: `./site.sh build` or `./site.sh serve --port 3007`.
# Uses mdbook and mdbook-katex from PATH when both are there, and
# otherwise takes the versions that CI pins (mdbook 0.5.4, mdbook-katex
# 0.10.0) from nixpkgs for this one command.
set -euo pipefail
cd "$(dirname "$0")/.."
if command -v mdbook >/dev/null && command -v mdbook-katex >/dev/null; then
  exec mdbook "$@"
fi
exec nix --extra-experimental-features 'nix-command flakes' shell nixpkgs#mdbook nixpkgs#mdbook-katex -c mdbook "$@"

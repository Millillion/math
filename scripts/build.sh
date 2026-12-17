#!/usr/bin/env bash
# Build every Lean module one at a time (keeps memory low), then print the axiom audit.
# Usage: scripts/build.sh            (all projects)
#        scripts/build.sh <Library>  (one library, e.g. CyclotomicSupercongruences)
set -euo pipefail
cd "$(dirname "$0")/.."
libs=("$@")
[ ${#libs[@]} -eq 0 ] && libs=($(grep -A1 '^\[\[lean_lib\]\]' lakefile.toml | sed -n 's/^name = "\(.*\)"/\1/p'))
for lib in "${libs[@]}"; do
  dir=$(grep -A2 "name = \"$lib\"" lakefile.toml | sed -n 's/^srcDir = "\(.*\)"/\1/p')
  for f in $(find "$dir/$lib" -name '*.lean' | sort); do
    mod=${f#$dir/}; mod=${mod%.lean}; mod=${mod//\//.}
    echo "== $mod"
    lake build "$mod" 2>&1 | grep -E '^error|error:' || true
  done
  lake build "$lib" 2>&1 | tail -1
done
echo "== axiom audit"
lake env lean Audit.lean 2>&1 | grep -v 'manifest out of date'

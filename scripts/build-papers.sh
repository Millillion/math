#!/usr/bin/env bash
# Compile every projects/<name>/paper/main.tex and copy the PDF to papers/<name>.pdf.
# Needs the Tectonic LaTeX engine (https://tectonic-typesetting.github.io) on PATH or in ~/.local/opt/tectonic.
set -euo pipefail
cd "$(dirname "$0")/.."
TECTONIC=$(command -v tectonic || echo "$HOME/.local/opt/tectonic/tectonic")
mkdir -p papers
for tex in projects/*/paper/main.tex; do
  name=$(basename "$(dirname "$(dirname "$tex")")")
  echo "== $name"
  (cd "$(dirname "$tex")" && "$TECTONIC" -X compile main.tex 2>&1 | grep -E 'warning|error' || true)
  mv "$(dirname "$tex")/main.pdf" "papers/$name.pdf"
done
ls -la papers

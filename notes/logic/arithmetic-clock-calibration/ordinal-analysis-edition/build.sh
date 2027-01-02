#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
for i in 1 2 3; do pdflatex -halt-on-error -interaction=nonstopmode frontmatter.tex; done
for d in 0[1-7]-*/; do
  (cd "$d"; for i in 1 2 3; do pdflatex -halt-on-error -interaction=nonstopmode manuscript.tex; done)
done
python check-theorem-status.py
python assemble.py

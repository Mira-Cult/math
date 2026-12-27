#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
LEAN_BIN="${LEAN_BIN:-lean}"
version="$("$LEAN_BIN" --version)"
printf '%s\n' "$version"
[[ "$version" == *"4.36.0"* && "$version" == *"611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9"* ]] || { echo "Wrong Lean toolchain" >&2; exit 1; }
sha256sum -c SHA256SUMS
out="${1:-$(mktemp -d)}"
mkdir -p "$out"
out="$(cd "$out" && pwd)"
[[ -z "$(find "$out" -mindepth 1 -maxdepth 1 -print -quit)" ]] || { echo "Output directory must be empty" >&2; exit 1; }
export LEAN_PATH="$out"
while IFS= read -r mod; do
  echo "=== $mod ==="
  "$LEAN_BIN" -j1 -M1800 -DElab.async=false -DwarningAsError=true -o "$out/$mod.olean" "src/$mod.lean" 2>&1 | tee "$out/$mod.log"
done < MODULES.txt
python3 - "$out" <<'PY'
import pathlib,re,sys
logs=list(pathlib.Path(sys.argv[1]).glob("*.log"))
names=set()
for p in logs:
 for line in p.read_text().splitlines():
  m=re.search(r"depends on axioms: \[([^]]*)\]",line)
  if m: names.update(a.strip() for a in m.group(1).split(",") if a.strip())
names = {"Classical.choice" if n == "choice" else n for n in names}
assert names <= {"propext","Quot.sound","Classical.choice"}, names
print("Dependency reports: standard axioms only:",sorted(names))
print("Built",len(logs),"source modules")
PY

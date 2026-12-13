#!/usr/bin/env bash
# Lean 4.33.0-rc1. Build one profile or the union. Never loads a previous
# machine olean. Mathlib and its package cache are external prerequisites.
set -euo pipefail
HERE="$(cd "$(dirname "$0")" && pwd)"
UP="$(cd "${1:?path to apgoucher/z2_eq_bm4 with mathlib cache}" && pwd)"
CASE="${2:-all}"
case "$CASE" in 83|86|87|all) ;; *) echo 'profile must be 83, 86, 87 or all' >&2;exit 2;; esac
LEAN="${LEAN_RC1:-$(command -v lean)}"
LEAN="$(cd "$(dirname "$LEAN")" && pwd)/$(basename "$LEAN")"
(cd "$UP"; "$LEAN" --version | grep -F 62eed1db4d67)
test "$(git -C "$UP" rev-parse HEAD)" = 9bd7bb00bf9f6f191be45704c38b9f019278765c
(cd "$UP"; sha256sum -c "$HERE/upstream.sha256")
(cd "$HERE"; sha256sum -c SHA256SUMS)
OUT="$(mktemp -d "${TMPDIR:-/tmp}/z2-ribbon.XXXXXXXX")"
OUT="$(cd "$OUT" && pwd)"
echo "Fresh build: $OUT"
mkdir -p "$OUT/lib"
PKGS="$(find "$UP/.lake/packages" -type d -path '*/.lake/build/lib/lean' | LC_ALL=C sort | paste -sd:)"
test -n "$PKGS"
export LEAN_PATH="$OUT/lib:$PKGS" LEAN_NUM_THREADS=1
flags=(-j1 -DElab.async=false --trust=0 -DwarningAsError=true)
compile() {
  local root="$1" unit="$2" rel
  shift 2
  rel="${unit//./\/}"
  echo "COLD $unit"
  mkdir -p "$OUT/lib/$(dirname "$rel")"
  (cd "$root"; "$LEAN" "${flags[@]}" "$@" -o "$OUT/lib/$rel.olean" "$rel.lean")
}
while read -r unit; do compile "$UP" "$unit";done < "$HERE/bm4.order"
# Existing bridge sources use three weak tactic style linter exceptions.
# No theorem statement, kernel, trust or axiom option is changed.
while read -r unit; do
  if grep -Fxq "$unit" "$HERE/legacy-style.order"; then
    compile "$HERE/src" "$unit" -Dweak.linter.unreachableTactic=false \
      -Dweak.linter.unnecessarySeqFocus=false -Dweak.linter.unusedTactic=false
  else
    compile "$HERE/src" "$unit"
  fi
done < "$HERE/$CASE.order"
wire() {
  local key="$1" name="$2"
  (cd "$HERE/src"; "$LEAN" "${flags[@]}" --run "$name.lean" new) > "$OUT/$key.raw"
  (cd "$OUT"; sha256sum -c "$HERE/$key.raw.sha256")
  echo "VERIFIED $key: $OUT/$key.raw"
}
if [ "$CASE" = 83 ] || [ "$CASE" = all ]; then wire 83 Z2Redeem83Wire; fi
if [ "$CASE" = 86 ] || [ "$CASE" = all ]; then wire 86 Z2Divide86Wire; fi
if [ "$CASE" = 87 ] || [ "$CASE" = all ]; then wire 87 Z2Divide19Wire; fi

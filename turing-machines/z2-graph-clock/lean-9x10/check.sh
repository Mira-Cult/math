#!/usr/bin/env bash
# Lean 4.33.0-rc1. Rebuild one compact graph-clock chart. Never loads a previous
# machine olean. Mathlib and its package cache are external prerequisites.
set -euo pipefail
HERE="$(cd "$(dirname "$0")" && pwd)"
UP="$(cd "${1:?path to apgoucher/z2_eq_bm4 with mathlib cache}" && pwd)"
PROFILE="${2:-82}"
case "$PROFILE" in
  81) WIRE=Z2Entry81Wire ;;
  82) WIRE=Z2Orphan82Wire ;;
  83) WIRE=Z2NineInk83Wire ;;
  92) WIRE=Z2EightInk92Wire ;;
  100) WIRE=Z2SevenInk100Wire ;;
  95) WIRE=Z2SevenInk95Wire ;;
  116) WIRE=Z2CreditSix116Wire ;;
  107) WIRE=Z2CreditSix107Wire ;;
  161) WIRE=Z2CrownFive161Wire ;;
  149) WIRE=Z2Pair50x3_149Wire; PAIR=50x3 ;;
  148) WIRE=Z2Pair38x4_148Wire; PAIR=38x4 ;;
  152) WIRE=Z2Pair51x3_152Wire; PAIR=51x3 ;;
  162) WIRE=Z2Pair41x4_162Wire; PAIR=41x4 ;;
  200-101) WIRE=Z2Triple101x2_200Wire; PAIR=101x2 ;;
  198) WIRE=Z2Triple100x2_198Wire; PAIR=100x2 ;;
  197) WIRE=Z2Triple99x2_197Wire; PAIR=99x2 ;;
  238) WIRE=Z2Quad120x2_238Wire; PAIR=120x2 ;;
  250) WIRE=Z2Quad126x2_250Wire; PAIR=126x2 ;;
  257) WIRE=Z2Pair129x2_257Wire; PAIR=129x2 ;;
  275) WIRE=Z2Pair138x2_275Wire; PAIR=138x2 ;;
  *) echo "profile must be 81, 82, 83, 92, 95, 100, 107, 116, 148, 149, 152, 161, 162, 200-101, 197, 198, 238, 250, 257, or 275" >&2; exit 2 ;;
esac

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
done < "$HERE/$PROFILE.order"
(cd "$HERE/src"; "$LEAN" "${flags[@]}" --run "$WIRE.lean" new) > "$OUT/$PROFILE.raw"
if [[ -n "${PAIR:-}" ]]; then
  (cd "$HERE/src"; "$LEAN" "${flags[@]}" --run "$WIRE.lean" source) > "$OUT/source.raw"
fi
if [[ "$PROFILE" == 257 ]]; then
  (cd "$HERE/src"; "$LEAN" "${flags[@]}" --run "$WIRE.lean" original) > "$OUT/original.raw"
fi
(cd "$OUT"; sha256sum -c "$HERE/$PROFILE.raw.sha256")
if [[ "${CHECK_NATIVE:-0}" == 1 ]]; then
  if [[ -n "${PAIR:-}" ]]; then
    P="$HERE/../ordinary-$PAIR"
    (cd "$P"; sha256sum -c SHA256SUMS)
    racket "$P/check.rkt" "$OUT/source.raw" "$OUT/$PROFILE.raw" "$P/spec.rktd"
  else
    (cd "$HERE/src"; "$LEAN" "${flags[@]}" --run "$WIRE.lean" ghost) > "$OUT/shadow.raw"
    racket "$HERE/check$PROFILE.rkt" "$OUT/$PROFILE.raw" "$OUT/shadow.raw"
  fi
fi
echo "VERIFIED $PROFILE: $OUT/$PROFILE.raw"

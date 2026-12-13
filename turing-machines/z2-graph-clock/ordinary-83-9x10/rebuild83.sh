#!/bin/sh
set -eu
: "${1:?10+10/98 sources}" "${2:?12+9/102 sources}" "${3:?15+9/104 sources}" "${4:?checked-98-17-9 rktd}"
: "${5:?9+10/87 sources}"
here=$PWD
parent=$(cd "$5" && pwd)
old=$(cd "$1" && pwd)
prev=$(cd "$2" && pwd)
base=$(cd "$3" && pwd)
wire=$(cd "$(dirname "$4")" && pwd)/$(basename "$4")
sha256sum -c SHA256SUMS
(cd "$parent" && sha256sum -c "$here/parent19.sha256")
(cd "$old" && sha256sum -c "$parent/parent20.sha256")
(cd "$prev" && sha256sum -c "$old/parent21.sha256")
(cd "$base" && sha256sum -c "$old/parent24.sha256")
work=$(mktemp -d "$here/build.XXXXXXXX")
echo "build: $work"
if [ "${NATIVE_ONLY:-0}" != 1 ];then
  : "${PARENT_OUT:?fresh verified 10+10/98 out directory}" "${LEAN_RC1:?Lean 4.33.0-rc1}" "${PRIOR_LEAN_PATH:?98/17/9 objects and dependencies}"
  PARENT_OUT=$(cd "$PARENT_OUT" && pwd)
  SPLIT_DIR=$(cd "$PARENT_OUT/.." && pwd)
  (cd "$SPLIT_DIR" && sha256sum -c "$here/split20-source.sha256")
fi
cp "$parent/divider19.rkt" "$old/regular-ribbons.rkt" "$old/split20.rkt" "$old/lean20.sh" direct.py ./*.rkt ./lean/*.lean "$work/"
cd "$work"
racket redeem83.rkt "$prev" "$base" "$wire" pallet
cmp pallet.raw "$here/palette83.raw"
cmp pallet.rktd "$here/palette83.rktd"
racket check83.rkt "$prev" "$base" "$wire" pallet.rktd
if [ "${NATIVE_ONLY:-0}" = 1 ]; then exit 0; fi
unset PYTHONOPTIMIZE
python3 -B direct.py "$SPLIT_DIR"
sha256sum -c "$here/direct-source.sha256"
export PRIOR_LEAN_PATH="$PARENT_OUT:$PRIOR_LEAN_PATH"
sh lean20.sh $(cat direct-units)
sh lean20.sh Z2Redeem83Bridge Z2Redeem83Suffix Z2Redeem83Final
export LEAN_PATH="$PWD/out:$PRIOR_LEAN_PATH"
for k in new ghost; do
  "$LEAN_RC1" -j1 -DElab.async=false --trust=0 -DwarningAsError=true \
    --run Z2Redeem83Wire.lean "$k" > "$k.raw"
done
cmp pallet.raw new.raw
racket check83.rkt "$prev" "$base" "$wire" pallet.rktd ghost.raw
echo "PASS: 9+10/83, all paid rows, all logical rows, exact nursery and recurrence."

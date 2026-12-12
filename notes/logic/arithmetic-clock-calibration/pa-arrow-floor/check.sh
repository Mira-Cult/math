#!/bin/sh
# Minimal cold check: just Std, the inherited machine and the three additions.
set -eu
cd "$(dirname "$0")"
LEAN=${LEAN:-lean}
"$LEAN" --version | grep -F 'version 4.36.0'
printf '%s  %s\n' 0c621b16926b333c1750dea05785b444269da486719a78964d254d1f0410cb6d ../core/src/ApertureGraded.lean | sha256sum -c -
D=$(mktemp -d "${TMPDIR:-/tmp}/arrow-check.XXXXXXXX")
trap 'rm -rf "$D"' EXIT
cp ../core/src/ApertureGraded.lean ApertureArrow.lean ApertureArrowSafe.lean ApertureArrowAudit.lean "$D"/
cd "$D"
export LEAN_PATH="$D"
for m in ApertureGraded ApertureArrow ApertureArrowSafe ApertureArrowAudit; do
    "$LEAN" -j1 --trust=0 -DwarningAsError=true -o "$m.olean" "$m.lean"
done

#!/bin/sh
# Lean 4.36.0. The historical sources use two deprecated aliases, but
# all other warnings are errors; the kernel trust level is explicitly 0.
set -eu
cd "$(dirname "$0")"
LEAN="${LEAN:-lean}"
"$LEAN" --version
# This closure imports only Lean's standard library.
export LEAN_PATH="$(pwd)"
for m in BoundedCountdown RelativeCountdown RelativeMajorant; do
  "$LEAN" --trust=0 -DwarningAsError=true -Dlinter.deprecated=false -o "$m.olean" "$m.lean"
done

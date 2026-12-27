#!/bin/sh
set -eu
cd "$(dirname "$0")"
sha256sum -c SOURCE-SHA256SUMS
LEAN="${LEAN:-lean}"
"$LEAN" --version | grep -F 'version 4.30.0,'
export LEAN_PATH=.
for m in C1Interpolation C1Elementarity C1DirectLimit C1Canonical C1WitnessBound C1CancellationFragment C1Comparison C1BraidBridge TropicalCert C1Dynnikov C1DynnikovCertificate C1AcyclicComplete C1FairLimit C1FairCanonical; do
  echo "=== $m ==="
  if [ "$m" = C1Comparison ]; then
    "$LEAN" --trust=0 -DwarningAsError=true -Dlinter.constructorNameAsVariable=false -o "$m.olean" "$m.lean"
  else
    "$LEAN" --trust=0 -DwarningAsError=true -o "$m.olean" "$m.lean"
  fi
done

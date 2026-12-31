#!/bin/sh
# Fail-fast smoke and declaration audits for the canonical capability API.
set -eu
cd "$(dirname "$0")"
lake build
strict() {
  lake env lean --trust=0 -DwarningAsError=true -DElab.async=false "$1"
}
strict CapabilityAudit.lean
strict GranularAudit.lean
strict MatrixAudit.lean
strict OrdinalAnalysis/AdapterExamples.lean
strict OrdinalAnalysis/TransportExamples.lean
scratch=$(mktemp -d)
trap 'rm -rf "$scratch"' EXIT HUP INT TERM
for domain in Derivation Justification Notation Reduction Calibration Realization Strategy Operator Resource Strength; do
  file="$scratch/Domain${domain}.lean"
  printf 'import OrdinalAnalysis.Capability.%s\n\n' "$domain" > "$file"
  grep "^#check OrdinalAnalysis\.Capability\.${domain}\." MatrixAudit.lean >> "$file"
  strict "$file"
done
printf '%s\n' 'All canonical capability IDs and ten independent domain imports passed.'

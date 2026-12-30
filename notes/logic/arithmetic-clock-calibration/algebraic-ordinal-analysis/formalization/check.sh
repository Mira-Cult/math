#!/usr/bin/env bash
set -euo pipefail
here="$(cd "$(dirname "$0")" && pwd)"
root="$(cd "$here/../../../../.." && pwd)"
export LEAN="${LEAN_BIN:-${LEAN:-lean}}"
out="${1:-$(mktemp -d)}"
exec python3 "$root/lean/algebraic-ordinal-analysis/replay/replay.py" "$out"

#!/bin/sh
set -eu
cd "$(dirname "$0")"
sha256sum -c SOURCE-SHA256SUMS
python3 replay-canonical-period-bridge.py --upstream upstream --bridge-dir bridge --comparator-dir bridge --lean "${LEAN:-lean}"

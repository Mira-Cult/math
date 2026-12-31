#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
lake build
lake env lean --trust=0 -DwarningAsError=true -DElab.async=false Verification.lean

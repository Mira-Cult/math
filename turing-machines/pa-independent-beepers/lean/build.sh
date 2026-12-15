#!/bin/sh
set -eu
cd "$(dirname "$0")"
SOURCE=$(pwd)
JOB=$(mktemp -d "${TMPDIR:-/tmp}/pa-independent-beepers-lean-XXXXXX")
trap 'rm -rf "$JOB"' EXIT HUP INT TERM
PACKAGE="$JOB/turing-machines/pa-independent-beepers"
mkdir -p "$PACKAGE/lean" "$JOB/lean/tmlib"
cp -R "$SOURCE/BeeperPA" "$PACKAGE/lean/"
cp -R "$SOURCE/../machines" "$PACKAGE/"
LIB="$SOURCE/../../../lean/tmlib"
cp -R "$LIB/Shared" "$LIB/TMLib" "$JOB/lean/tmlib/"
cp "$LIB/Shared.lean" "$LIB/TMLib.lean" "$LIB/lakefile.toml" \
   "$LIB/lake-manifest.json" "$LIB/lean-toolchain" "$JOB/lean/tmlib/"
cp "$SOURCE/BeeperPA.lean" "$SOURCE/CheckBytes.lean" "$SOURCE/lakefile.toml" \
   "$SOURCE/lake-manifest.json" "$SOURCE/lean-toolchain" "$PACKAGE/lean/"
cd "$PACKAGE/lean"
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-1}"
lake env lean --version
lake build
lake env lean --run CheckBytes.lean

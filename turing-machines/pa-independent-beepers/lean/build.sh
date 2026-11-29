#!/bin/sh
set -eu
cd "$(dirname "$0")"
SOURCE=$(pwd)
JOB=$(mktemp -d "${TMPDIR:-/tmp}/pa-independent-beepers-lean-XXXXXX")
trap 'rm -rf "$JOB"' EXIT HUP INT TERM
mkdir "$JOB/lean"
cp -R "$SOURCE/BeeperPA" "$JOB/lean/"
cp -R "$SOURCE/../machines" "$JOB/"
cp "$SOURCE/BeeperPA.lean" "$SOURCE/CheckBytes.lean" "$SOURCE/lakefile.toml" \
   "$SOURCE/lake-manifest.json" "$SOURCE/lean-toolchain" "$JOB/lean/"
cd "$JOB/lean"
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-1}"
lake env lean --version
lake build
lake env lean --run CheckBytes.lean

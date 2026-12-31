#!/bin/sh
set -eu
cd "$(dirname "$0")"
lake build
for f in ParameterFreeReaders/*.lean ParameterFreeReaders.lean; do
  lake env lean -DwarningAsError=true "$f"
done

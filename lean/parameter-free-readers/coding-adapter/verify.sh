#!/bin/sh
set -eu
cd "$(dirname "$0")"
lake build
for f in ParameterFreeReadersCoding/*.lean ParameterFreeReadersCoding.lean; do
  lake env lean -DwarningAsError=true "$f"
done

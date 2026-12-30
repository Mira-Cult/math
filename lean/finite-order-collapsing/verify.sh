#!/bin/sh
set -eu
cd "$(dirname "$0")"
lake update --keep-toolchain
lake build +FiniteOrderCollapsing:olean +FiniteOrderCollapsing.Examples:olean
for f in $(find ../collapsing-ordinals/CollapsingOrdinals FiniteOrderCollapsing -name '*.lean' | LC_ALL=C sort); do
    echo "CHECK $f"
    lake env lean -DwarningAsError=true "$f"
done
for f in ../arithmetic-coding/ArithmeticCoding/PRCourse.lean ../collapsing-ordinals/CollapsingOrdinals.lean FiniteOrderCollapsing.lean; do
    echo "CHECK $f"
    lake env lean -DwarningAsError=true "$f"
done

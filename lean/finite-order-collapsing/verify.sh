#!/bin/sh
set -eu
cd "$(dirname "$0")"
lake update --keep-toolchain
lake build +FiniteOrderCollapsing:olean +FiniteOrderCollapsing.Examples:olean +FiniteOrderCollapsing.PRA:olean
if [ "${1:-}" = "--worked" ]; then
    lake build +FiniteOrderCollapsing.Examples.Worked.DemoRun:olean \
        +FiniteOrderCollapsing.Examples.Worked.Export:olean \
        +FiniteOrderCollapsing.Examples.Worked.BranchTrace:olean \
        +FiniteOrderCollapsing.Examples.Worked.TraceTable:olean
    files=$(find ../collapsing-ordinals/CollapsingOrdinals FiniteOrderCollapsing -name '*.lean' | LC_ALL=C sort)
else
    files=$(find ../collapsing-ordinals/CollapsingOrdinals FiniteOrderCollapsing -path '*/Examples/Worked' -prune -o -name '*.lean' -print | LC_ALL=C sort)
fi
for f in $files; do
    echo "CHECK $f"
    lake env lean -DwarningAsError=true "$f"
done
for f in ../arithmetic-coding/ArithmeticCoding/PRCourse.lean ../collapsing-ordinals/CollapsingOrdinals.lean ../pra-logic/PRALogic/ModelAutomation/Packed*.lean FiniteOrderCollapsing.lean; do
    echo "CHECK $f"
    lake env lean -DwarningAsError=true "$f"
done

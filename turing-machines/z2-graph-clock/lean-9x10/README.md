# Rebuild the 9×10 proofs

This folder contains the shared Lean source closure for the 83-arm and
86-arm releases and their 87-arm predecessor. It rebuilds all local
machine modules and the needed BM4 source modules into a fresh temporary
directory. It does not read the private repository or earlier machine
build artifacts.

Prerequisites: Lean 4.33.0-rc1 (the included `lean-toolchain`), Git,
Bash, and the package cache for the pinned public BM4 project.

```sh
git clone https://github.com/apgoucher/z2_eq_bm4.git
git -C z2_eq_bm4 checkout --detach 9bd7bb00bf9f6f191be45704c38b9f019278765c
(cd z2_eq_bm4 && lake exe cache get)
bash check.sh ./z2_eq_bm4 83   # or 86, 87, all
```

Pass the absolute BM4 checkout path if building from another directory.
If needed, set `LEAN_RC1` to the matching Lean binary. The script verifies
source and emitted-table hashes, not an executable hash. Its Lean invocations
use trust zero and treat warnings as errors. See the script for three
legacy tactic-style linter settings, which do not change the logic.

For the two release charts, the final theorems are
`Z2Redeem83Final.recurrenceAndPaid` and `Z2Divide86Final.recurrenceAndPaid`.
Each proves actual infinite marked recurrence and a defined instruction at
every time on the literal blank start. Neither is a Z₂ nonprovability theorem.

The external BM4 project is Andrew Goucher's
[proof and source](https://github.com/apgoucher/z2_eq_bm4/tree/9bd7bb00bf9f6f191be45704c38b9f019278765c).
The pinned dependency manifest uses Mathlib revision
`eba3d887fc52c98627f4b81507c0efc3096e91b9`.

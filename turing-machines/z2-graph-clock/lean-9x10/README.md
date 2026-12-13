# Rebuild the 82-arm proof

This folder contains the complete local Lean source closure for the
82-arm 9×10 beeper. It rebuilds the machine and required BM4 modules
into a fresh temporary directory. It does not read math-wip or a prior
machine build.

Use Bash, Git, Lean 4.33.0-rc1 (the included `lean-toolchain`), and
the package cache from the pinned public BM4 project:

```sh
git clone https://github.com/apgoucher/z2_eq_bm4.git
git -C z2_eq_bm4 checkout --detach 9bd7bb00bf9f6f191be45704c38b9f019278765c
(cd z2_eq_bm4 && lake exe cache get)
bash check.sh ./z2_eq_bm4
```

If needed, set `LEAN_RC1` to the matching Lean binary. The script checks
source and emitted-table hashes. Lean is run with trust zero and
warnings as errors. The script records three legacy tactic-style linter
settings; these do not change the proof logic.

The result is `Z2Orphan82Final.recurrenceAndPaid`: this literal chart
beeps infinitely often from blank and has a defined instruction at every
time. The separate Z₂ nonprovability theorem is still open.

The external BM4 proof is [Andrew Goucher's pinned source](https://github.com/apgoucher/z2_eq_bm4/tree/9bd7bb00bf9f6f191be45704c38b9f019278765c);
its dependency manifest uses Mathlib revision
`eba3d887fc52c98627f4b81507c0efc3096e91b9`.

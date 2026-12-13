# Every nonprincipal ℤ-Ramsey ultrafilter is selective

Every nonprincipal ultrafilter on the integers that is Ramsey for translation-invariant pair colorings is selective. It has a member with distinct pairwise distances and is a P-point in both standard countable formulations.

The theorem is conditional on a nonprincipal ℤ-Ramsey ultrafilter, and does not assert its existence. The supplementary results in the companion paper are not Comparator targets.

Original proof: [Mira-Cult/math](https://github.com/Mira-Cult/math/tree/e2fba9cc7027dd626d7afa2b5501736a5fbe2197/notes/set-theory/z-ramsey-ultrafilters). The substantive Lean modules from that commit are unchanged. Challenge defines the mathematical objects without importing the proof. Solution proves the matching target statements.

Replay: `lake build Challenge Solution Audit` and `lake env leanchecker --fresh Solution`. The intentional holes in Challenge are not holes in Solution. Official full Comparator verification is a separate check on the pinned submission commit.

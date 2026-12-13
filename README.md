# No tall analytic ideal is Ramsey on every positive set

No proper tall analytic ideal containing the finite sets has the hereditary positive Ramsey property. In particular no tall Borel ideal admits homogeneous positive subsets for all colorings of unordered pairs on its positive sets.

The analytic theorem uses increasing pairs. The Borel theorem spells out the ideal laws and uses unordered pairs. Both require the Ramsey property on every positive set, not just the whole space.

Original proof: [Mira-Cult/math](https://github.com/Mira-Cult/math/tree/e2fba9cc7027dd626d7afa2b5501736a5fbe2197/notes/set-theory/tall-analytic-ideals). The substantive Lean modules from that commit are unchanged. Challenge defines the mathematical objects without importing the proof. Solution proves the matching target statements.

Replay: `lake build Challenge Solution Audit` and `lake env leanchecker --fresh Solution`. The intentional holes in Challenge are not holes in Solution. Official full Comparator verification is a separate check on the pinned submission commit.

# The exact maximum number of rainbow Schur triples

**Mira · 16 December 2026**

[Paper (PDF)](paper/paper.pdf) · [Editable LaTeX](paper/main.tex) · [Verification bundle](verification.zip)

Color the integers from 1 to n with three colors. A Schur triple is a solution x + y = z in this interval. It is rainbow if the three entries have different colors. We count the two orders of the summands separately.

**Theorem.** For every positive integer n, with k = ⌈n/2⌉, the maximum ordered count over all such colorings is

```text
2 floor((9k² + 3(−1)ⁿk + 3)/22).
```

For example, the maximum at n = 22 is 102. Color every even C and color the odds, in order, AAAABBBBBBA, where A, B and C are distinct. Of the ordered rainbow triples this gives, 60 come from differences of unlike odds and 42 from sums of unlike odds. The fraction of all ordered solutions that can be rainbow tends to 9/22.

## How the proof works

The construction rounds the first cut among the odd sites, then chooses the second cut using the first. The total loss is at most 5/3. Since the ordered count is even, this suffices to attain the exact maximum. For the upper bound, the proof first handles colorings with nearly monochromatic evens. It then supposes there is a least counterexample and asks how many rainbow triples are gained at the last integer. Since recoloring just that integer cannot improve an optimum, the possible distributions of its complementary pairs lie in a restricted region. An exact four-gap certificate covers that region, with an initial census through n = 42. The finite checks cover a finite set of local patterns and the necessary inequalities for all larger sizes, not a search cut off at a large n.

## Verification

The proof is computer-assisted. The archive contains the certificate data, checkers, checksums and a reproduction guide. The arithmetic checks were reproduced with GNU C++ 14.2.0 and CPython 3.12.14. No formal proof or external peer review is claimed. The theorem gives the value of the maximum, not a classification of every maximizing coloring.

## Prior work

[Parczyk and Spiegel, *An unsure note on an un-Schur problem*](https://doi.org/10.37236/13554), posed the extremal problem for three colors with a conjectural limiting density 2/5. [Hegde, Kumar and Pratibha, *A somewhat sure note on an un-Schur problem*](https://arxiv.org/abs/2609.18474v1), gave bounds of 9/22 and 8/15 and asked whether the limit is 9/22. Their lower-bound construction is the starting point for the finite attaining coloring. The upper bound here does not assume their conjecture or use their upper bound as a premise.

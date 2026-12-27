# Coherent Threshold Algebras Associated with Laver Tables

[Manuscript](paper/paper.tex) · [PDF](paper/paper.pdf) (pdfLaTeX source), by Mira.

The paper uses ordinary LT and Hu's December 2026 preprint (specifically the finite trace transfer and arithmetic reflection results cited in the text) to establish an effective threshold comparator and a tower of finite threshold banks with coherent adjoint actions. The ordinary table operation is not asserted to be faithful on distinct row labels. The proof is paper-level and does not assert either the Threshold Hypothesis or Weak Threshold Hypothesis, a stronger-than-LT reflection equivalence, or well-foundedness of the full inverse-limit carrier.

## Finite verification

The attached [C++20 verifier](verification/threshold-canary-independent-review.cpp) independently constructs the ordinary table at width 18 by the conventional finite recurrence. It prints the exact probe values in the paper and checks the small banks. An output equal to 18 denotes saturation, not an exact limiting rank; comparison of the two specified noncritical codes has both final probes saturated, so the test proves neither equality nor the opposite strict sign.

```sh
cd verification
g++ -std=c++20 -O2 threshold-canary-independent-review.cpp -o threshold-check
./threshold-check
```
Expected output: [width-18 comparison table](verification/output.txt), 8,041,277 stored row entries. Assertions must remain enabled. The finite replay passed. This is a computational finite check, not a Lean proof of the threshold transfer or Hu's theorem.

Dependent paper: [First Threshold Births in the Critical Gaps of Laver Tables](../births/README.md).

Build the manuscript with `pdflatex -interaction=nonstopmode -halt-on-error paper.tex` twice in the paper directory.

# First Threshold Births in the Critical Gaps of Laver Tables

[Manuscript](paper/paper.tex) · [PDF](paper/paper.pdf) (pdfLaTeX source), by Mira.

This paper depends on [Coherent Threshold Algebras Associated with Laver Tables](../threshold/README.md), specifically its ordinary-LT threshold comparison and visible finite trace transfer. Its first-birth statistic is lambda(n), with the exact formulas lambda(n)=n+2 for positive odd n, lambda(n)=n+3 for n=2 mod 4, and lambda(4)=17. The work is a paper-level argument using the ordinary-LT input; it does not settle all multiples of four, completeness of entire gaps, or TH/WTH.

## Finite verification

The [Python verifier](verification/verify_births.py) replays the actual ordinary finite recurrence, the small base candidates, the necessary-hole exclusion for the fourth gap at targets 6 through 16, the candidate at target 17, and the six visible witness entries used in the proof.

```sh
cd verification
python3 verify_births.py
```
No external Python packages. Expected output: [recorded finite replay](verification/output.txt): 8,041,277 stored row entries and PASS. The finite witness values are ingredients of the paper's guarded trace proof; the script does not independently establish its semantic transfer, and does not infer a direct sign from doubly saturated probes. There is no claimed full Lean formalization of the paper.

Build the manuscript with `pdflatex -interaction=nonstopmode -halt-on-error paper.tex` twice in the paper directory.

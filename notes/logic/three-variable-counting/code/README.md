# Finite formula sanity check

Run from the note directory with Python 3.11 or later:

```bash
python3 code/check_uniform_formula.py
```

The script uses only the Python standard library. It constructs the upper-bound formula from the paper, interprets it on finite orders, and checks both separation and the recursively counted size for 122 parameter/order cases. Expected output is `122 checked`.

This computation checks finite syntax and variable binding examples. It does not prove either uniform asymptotic bound. The mathematical proof is in [`../paper/paper.pdf`](../paper/paper.pdf), with editable source at [`../paper/paper.tex`](../paper/paper.tex).

# Stair-28 in Lean

Start with [Theorem.lean](Stair28/Theorem.lean). It states directly that the blank-start machine beeps infinitely often, and shows the same result in terms of its actual state and read symbol. It separately states what PA cannot prove or refute. [Independence.lean](Stair28/Independence.lean) connects the machine proof to the arithmetic proof.

## Rebuild

From the public repository checkout, run:

```sh
bash turing-machines/pa-independent-beepers/extensions/stair28/lean/check.sh
```

Use Lean **4.33.1** on PATH or set `LEAN` to the compiler binary. The checker also needs Bash, Git and the standard `realpath` and `sha256sum` utilities. It builds the entire proof in a fresh temporary directory with no prebuilt project objects, checks both axiom lists, and runs the table/sidecar comparison and native replay. The replay is a separate executable check; the infinite claims come from the theorems.

`PUBLIC-STOCK.tsv` authenticates the existing public PA source modules by Git blob hash. `support/` contains only the added source dependencies needed by this proof, local to this certificate; no public tmlib package interfaces or targets are changed. `GENERIC-STOCK.tsv` and `SOURCE.sha256` pin the exact additions.

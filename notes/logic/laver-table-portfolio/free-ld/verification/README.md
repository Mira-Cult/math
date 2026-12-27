# Finite numerical verification

Build and run the finite check in this directory:

```sh
c++ -O2 -std=c++20 finite-canary.cpp -o finite-canary
./finite-canary
```

This uses C++20 for `has_single_bit` and `countr_zero`. It scans exact finite classical table rows and tests residue-composition idempotents, finite generator rank actions and canonical alignment minima through width exponent 18. The final expected count is `idempotent checks=524284`. The test does not establish general unboundedness, the continuum-freeness theorem, or the full PA equivalence.

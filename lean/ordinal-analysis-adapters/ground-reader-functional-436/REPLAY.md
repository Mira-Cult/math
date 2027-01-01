# Verification receipt

Lean 4.36.0 commit `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`.

- 123 qualified source modules and final umbrella: strict PASS. Individual replay used `lean --trust=0 -t0 -j1 -DElab.async=false -s262144 -DwarningAsError=true` against existing checked actual dependency artifacts. Shared beta/CRT library imported by its published qualified names, rather than copied.
- 256 nonempty axiom reports and 14 axiom-free reports: only `propext`, `Classical.choice`, `Quot.sound`; no sorry or custom axiom.
- Exact 44-entry current merged local manifest: `lake --wfail env lean --version` passed with the corresponding public configuration/manifest files and pinned Mathlib cache.
- Actual RCA accepted identity-source regression: successful typed elementary term and every stream/startup executes. Actual WKL accepted identity-source regression: certificate explicitly includes original WKL axiom leaf; compiler succeeds and outputs Cache.Total. These are kernel theorems, not an assertion that an existential source receipt was materialized by #eval.
- Independent external scoped-instance consumer: both inferred actual compiler dictionaries, exact admission law; #eval rejection-path tests produced false for RCA and WKL.
- Exact fresh and paid successful-image rank suprema ω^ω separately for both full source compilers.

This is a qualified package-module replay using existing compiled dependencies, plus an exact lock validation, not a fresh cold rebuild of all transitive packages.

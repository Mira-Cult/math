# Artifact identity

The two machine files are the literal blank-tape witnesses. Published Lean
source consists of their executable semantics, trace arithmetization, the
physical simulations, and the ordinal and PA bounding proofs used by the
reader-facing endpoints. The package does not include other concrete
machines, generated build products, or a dependency on private source.
See [attribution](ATTRIBUTION.md) for the earlier 51-state construction and
the proof-theoretic references.

| File | SHA-256 |
| --- | --- |
| [M27 machine](machines/M27/machine.tm) | `79315e09811a1b01ba19fa9b2b06bd1ba206bfd8b1fa9044577466c6ee42925d` |
| [M27 events](machines/M27/events.tsv) | `7e5e41344fa91b7a7cdeaf1ee1f95c1e74329e12f1d06d80d626175420c66aef` |
| [M28 machine](machines/M28/machine.tm) | `86de42686fba61066b9c92e4b8199a5ac64ff0833305af37a7727968e2cf9cc9` |

Run `cd lean && sh build.sh` from this package to check the Lean proofs and
the public files against the exact literals used by the theorems. The only
external Lean source is [Mira-Cult/tmlib](https://github.com/Mira-Cult/tmlib) at
the [locked revision](lean/lake-manifest.json).

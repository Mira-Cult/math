# Artifact identity

The machine files are literal blank-tape witnesses. Stair26 has a
[written proof](machines/M26/PROOF.md) and an exact finite replay. Its public
state numbering swaps original rows 0 and 19 and remaps every target. The
marked transition and event times are unchanged. The [public-table Lean proof](lean/BeeperPA/Stair26/PublicTable.lean)
checks that permutation for the entire run and proves the PA result for the
public table. The published Lean source includes executable semantics, trace arithmetization, the
physical simulations, and the ordinal and PA bounding proofs used by the
reader-facing endpoints. The proofs do not depend on private source.
See [attribution](ATTRIBUTION.md) for the earlier 51-state construction and
the proof-theoretic references.

| File | SHA-256 |
| --- | --- |
| [Stair26 machine](machines/M26/machine.tm) | `4a83bbd1deb4e2a7d264c001c9a55857c7e83ffbb8674df8aa6ce3ae0ad4d291` |
| [Stair26 events](machines/M26/events.tsv) | `f5b434ff221108f78e0e9aa74722c7ad4ac04b83b1071ba6c79e275030101d73` |
| [Stair26 designated-state companion](machines/M27StairState/machine.tm) | `aa58b5689bf70e84ad6c546957ba337d019b2b1e34619403453339ffdcd60695` |

The companion preserves the reviewed entry-19 table byte for byte.
[`Machine27StairState`](lean/BeeperPA/Machine27StairState.lean) checks that
table and its all-time projection. [`StateCompanion`](lean/BeeperPA/Stair26/StateCompanion.lean)
checks the event relation to the public entry-0 Stair26 table and the
designated-state PA claims using this repository's shared ordinal and trace
libraries. No private repository is required to verify the release.

## Archived witnesses

The [archived writeup](ARCHIVE.md) records these constructions. Their files
and Lean proofs remain at their original public paths. They are
distinct from the new designated-state companion.

| File | SHA-256 |
| --- | --- |
| [M27 machine](machines/M27/machine.tm) | `79315e09811a1b01ba19fa9b2b06bd1ba206bfd8b1fa9044577466c6ee42925d` |
| [M27 events](machines/M27/events.tsv) | `7e5e41344fa91b7a7cdeaf1ee1f95c1e74329e12f1d06d80d626175420c66aef` |
| [M28 machine](machines/M28/machine.tm) | `86de42686fba61066b9c92e4b8199a5ac64ff0833305af37a7727968e2cf9cc9` |

Run `cd lean && sh build.sh` from this package to check the Lean proofs and
the public files against the exact literals used by the theorems. The build
uses this repository’s [shared tmlib package](../../lean/tmlib) without
fetching it from GitHub. Earlier snapshots used the standalone repository at
revision `c95b19f49915812159e52bd22a59fa802c627908`.

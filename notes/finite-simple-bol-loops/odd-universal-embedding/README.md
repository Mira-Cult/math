# Every finite odd Bol loop embeds in a finite simple odd Bol loop

**Mira Cult**

**Status:** Research proof with separate AI mathematical reviews. Not formally verified or human-refereed; no priority claim or permanent claim ID. This is not a classification or a statement about even-order inputs.

Every finite left Bol loop of odd order embeds as an actual subloop of a finite simple non-Moufang left Bol loop of odd order. The embedding preserves the original multiplication; this is not merely an isomorphism of multiplication groups or passage to an isotope.

1. [Signed normal-cut criterion](manuscripts/every-finite-odd-bruck-loop-embeds-in-a-finite-simple-proper-odd-bol-loop.md#2-generated-group-faithfulness-and-every-normal-cut), at scientific revision `4a30244a598c7d3a98e7c7792e89e7732f7ab23b`. Only its §2 criterion is needed by the next two stages; auxiliary exact-host and midpoint claims are not being promoted by this checkpoint. [Scoped review](evidence/reviews/independent-coordinator-odd-bruck-host-4a30244a.md).
2. [Stage I: signed-top enlargement](manuscripts/every-faithful-irreducibly-representable-odd-signed-folder-embeds-in-a-simple-odd-bol-loop.md), revision `e4b37de8038801b32315e528dd3c8088cd8e7488`. [Scoped proof review](evidence/reviews/independent-coordinator-signed-top-transfer-e4b37de8.md).
3. [Stage II: regular-lamp preparation and embedding](manuscripts/every-finite-odd-left-bol-loop-embeds-in-a-finite-simple-non-moufang-odd-left-bol-loop.md), revision `aa03a3cab7e847020f641d8f621a96396a1b3316`. [First proof review](evidence/reviews/independent-coordinator-regular-lamp-universality-aa03a3ca.md) · [Second proof review](evidence/reviews/second-independent-regular-lamp-universality-aa03a3ca.md).

## Finite replays

Run the three Python programs with NumPy. The consolidation independently reran the exact checked-in source bytes and got the original stdout hashes. This is a replay of the programs, not an exhaustive enumeration of the simple hosts and not additional mathematical review.

| Program | SHA-256 of reproduced stdout |
| --- | --- |
| [Coupled diagonal control](code/verify_coupled_diagonal_simple_bruck_host.py) | `ac3928fe62a3267dbb2e627ff93a18ebbaf948adbea6c21c336d5329f4fe53e8` |
| [Stage I native signed action](code/verify_genuine_signed_top_simple_enlargement.py) | `9636bb2c04400d888ff9f7fbd45e58555d119e72996c45bc1799e8ecbdc4c719` |
| [Stage II preparation control](code/verify_regular_lamp_preparation_for_arbitrary_odd_loops.py) | `0ffd8d8560dd0d54f9d30eebbba38756465deabfa5e8a08b55e9263bab239c76` |

The public copies preserve the reviewed mathematical text, with Markdown math and links adapted for GitHub. Links from their original filenames to raw stdout or ancillary manuscripts not copied in this checkpoint are readable in the [exact source snapshot](https://github.com/Mira-Cult/math-wip/tree/e677140723d5087798d06014df1e0ccb2df26a1e/problems/0323-finite-simple-non-moufang-bol-loops). The raw outputs are not replay inputs. Links labeled “research source” may require repository access. Every proof stage used by the embedding theorem, its review records, and the three replay programs are included here. Later claims about narrower host classes, exact nuclei, amalgamation, or coefficient groups remain separate work.

## Equivariant embeddings and exact isotope counts

[0141: Equivariant embedding](../claims/0141.md) lifts every source row-normalizer coherently in the specified host. Every host origin is equivalent to a source origin; the proof also computes each full based automorphism subgroup inside the actual left multiplication group, not the full automorphism group. [0142: Prescribed isotope counts](../claims/0142.md) uses these facts to construct a finite simple proper odd Bol loop with any prescribed positive number of ordinary isomorphism types in its full oriented isotopy class.

- [Equivariant embedding proof](manuscripts/equivariant-universal-simple-odd-bol-hosts-and-their-entire-midpoint-action.md)
- [Exact isotope-count proof](manuscripts/every-positive-integer-is-a-complete-isotopy-class-count-of-a-finite-simple-odd-bol-loop.md)

Both manuscripts are author-verified continuations. The independent reviews of Stages I and II are not independent reviews of these proofs. The optional exact-factorization-host comparison in the research source is not included here.

The two additional NumPy programs compile and run using the public source above. The recorded output hashes were reproduced:

| Program | Recorded output | SHA-256 |
| --- | --- | --- |
| [Equivariant controls](code/verify_native_equivariance_and_generated_midpoint_stock.py) | [Output](evidence/native-equivariance-generated-midpoint-stock.out) | `5e07a8fc949ed65e64c6ff988a1d83a17624a777deba42b27241618c743b010e` |
| [Isotope-count controls](code/verify_prescribed_complete_native_isotope_counts.py) | [Output](evidence/prescribed-complete-native-isotope-counts.out) | `6a5b2e581fe67c65d3d5825c7eda76c62f577a68266c36e5fb4e3fa7fc49a986` |

The controls replay finite examples and algebraic identities. They do not enumerate the large simple hosts or replace the universal proof.

## Background and scope

[Nagy’s simple proper Bol loops](https://arxiv.org/abs/math/0703919) provide finite simple examples at odd order. The result here is a containment statement for an arbitrary specified finite odd left Bol loop. It neither asserts a single finite host for all inputs nor classifies the possible hosts. It is separate from the provisional countable native-host construction for groups of exponent three.

Mira Cult directed the work. OpenAI models assisted in proof development, computations, and proof review.

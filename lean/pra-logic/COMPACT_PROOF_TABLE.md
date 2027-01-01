# Compact PRA proof tables

Import `PRALogic.Compact` for a constructive, directly executable certificate
checker for the original quantifier-free `Aperture.PRA.Object` calculus. This
is not a new logic. The checker uses the original rules, hypotheses,
conclusions and side conditions; it compares syntax structurally rather than
via the legacy recursively paired natural numbers.

There are independent tables for primitive-recursive programs, terms, formulas,
contexts and proof rows. Every syntactic dependency and premise reference must
point backwards. The proof table stores each local rule once, with premise
indices. It checks a row against the array of previously established judgments.
A declared root is checked against its actual declared target. An independent
caller can additionally use `certify` or `tokenCheckFor` to compare the root
against an expected judgment.

## Producer and checker

```lean
import PRALogic.Compact
open Aperture.PRA.Object.Certificates.Compact
```

Use `Builder` and `emitRow` to construct a proof table bottom-up. Identical
syntax nodes, context lists and proof rows are interned. `compileBuilder`
validates the output against an explicit judgment and returns an optional
`CheckedPacked`, whose `derives` theorem is checked by Lean. `compileChecked`
imports existing constructive `Certificates.Checked` data; this can traverse
the supplied abstract tree, so prefer explicit row references for already
shared proof generation. The builder's successful outputs are proved correct;
a general theorem that every possible accepted certificate is successfully
packed by the producer is not asserted.

The portable stream is a versioned sequence of nonnegative decimal tokens
separated by whitespace. `decodeEncode` proves the token-level round trip.
`tokenCheckForSound` proves that an accepted stream matches and derives the
independently supplied expected judgment. `PackedTable.sound` and
`checkTableSound` prove soundness without expanding the abstract proof tree;
`treeAgreement` is an optional theorem relating it to an accepted original
tree. Routine checking never builds the old recursively paired integer or
expands shared proof rows.

From this package directory:

```sh
lake --wfail build +PRALogic.Compact +PRALogic.CompactProtocolLiteral
lake env lean --run Tools/CheckCompact.lean Tests/fixtures/protocol-compact.txt
lake env lean --run Tools/EmitProtocol.lean /tmp/protocol.txt
lake env lean --run Tests/CompactBenchmark.lean
```

The CLI validates the declared root and prints its context/formula table indexes.
An application checking a predetermined theorem must compare with its own target
using the library interface, not merely trust a file's declared root.

## Tests and actual arithmetic example

`CompactTests` checks ordinary symmetry, transitivity, shared premises, actual
primitive recursion and induction, and rejects missing/forward premises, wrong
root/context, malformed syntax/arity and failed induction freshness.
`CompactBuilderTests` exercises import of actual Checked data and shared rows.
`CompactProtocolFixture` constructs an instance of the original
`Automation.protocolClaim` through actual primitive-recursion, composition,
projection, equality, hypothesis, induction and implication rules.
The resulting text has 32 rows, 473 tokens and 1,059 bytes.
`CompactProtocolLiteral.literalAccepted` proves acceptance of its independently
materialized tokens against the original `protocolClaim` by kernel ordinary
`decide`, and `actualProtocolDerives` uses soundness to obtain the exact object
derivation. The builder runtime output also agrees with those materialized
tokens. There is no use of `native_decide` in this proof.

## Measured direct text replay

Measured with Lean 4.36.0 on one development machine, including parsing the
portable text on every iteration:

| Fixture | Rows | Edges | Tokens | Bytes | Replays / elapsed |
|---|---:|---:|---:|---:|---:|
| 30 symmetry wrappers | 31 | 30 | 205 | 431 | 1000 / 0.963 s |
| 30 shared binary transitivity levels | 31 | 60 | 265 | 571 | 1000 / 2.160 s |
| 1000 shared binary transitivity levels | 1001 | 2000 | 8025 | 19835 | 100 / 4.985 s |

All replays accepted. The benchmark process wall time was 10.573 seconds and
peak RSS was 709,920 KiB, including the Lean process and imports. These are
observations, not complexity claims. The checker avoids proof-tree expansion;
structural comparison and decoding may still traverse referenced term and
formula syntax.

The compact checker is a constructive certificate facility. It does not turn
arbitrary classical Lean proofs of the proposition `Object.Derives` into
executable proof data. In particular, a derivability theorem obtained by the
arbitrary-model completeness route in Lean-to-PRA has a different API from a
constructive `CheckedPacked` certificate.

# Automatic operational proof controller (Lean 4.36.0)

This optional package is the source-only refactor of the exact original automatic finite-order arithmetic proof controller. It reuses the existing theory, guarded proof, source transport, clock and accounting libraries. The standalone import is:

```lean
import OperationalController
```

## Reader guide

All declarations below are in the original namespaces (abbreviate
`StockSponsor.Live.Gentzen` as G and G.`Bare` as B). Read
`OperationalController/Physical/Public.lean` for the single import root,
then the named implementation module.

| Capability | Native statement | Source owner |
|---|---|---|
| Parse admitted source and execute automatically | B.Auto.load, B.Auto.loaded, B.Auto.compile | AutoCore |
| For each stream, obtain the actual ordered reader execution and receipt | G.Window.execute, G.Window.Executed | WindowExecution |
| Original input judgment, no unexplained proof substitution | B.Auto.genuineResult | AutoOutput |
| Every actual event paid, credit conservation, every row valid and billed | B.Auto.pays, B.Auto.interval | AutoPayment |
| Ordinary branch exact proof, fee, count, no queries | B.Auto.directStatement | AutoPayment |
| Interactive exact physical count, fee and ordered motor projection | B.Auto.activeStatement | PublicationAlias |
| Literal equality of independent publication term and actual printed output | B.Strategy.publication_eq | PublicationAlias |
| Actual unfiltered proof state at every chronological prefix | B.Auto.continuous, B.Auto.each, B.Auto.exactEdit | AutoLayout |
| Physical row location, accepted before/after, fee and debt | B.Auto.detailed, B.Auto.placedAt | AutoPlaced |
| Individual birth-to-retirement ownership, no omitted or duplicated losses | B.Auto.ledger | AutoTicketLedger |
| Negative ownership regression despite same length and summed price | B.Auto.duplicateDrop | tests/TicketRegression |

Every admitted Input and every Stream is covered. The interactive statement
has explicit hypotheses `Window.select i = some v` and `v.Executed o n r`;
the latter receipt exists by `Window.execute`. The exact count includes the
reader history, all response edits/closures, both terminal jobs, and
rule-by-rule Forge emission (including the renaming term). The ordinary
account is the credit/debit sum, not the number of physical events;
`Auto.ledger` separately proves exact occurrence-level ownership.

This does not assert a finite worst-case physical-step cap depending only
on the input proof, independent of replies. In particular, arbitrarily
long finite descending responses can require arbitrarily many actual reads.
It does not assert that all other arbitrary machine models have the same
accounting or a separate primitive-recursive physical-step cap.

## Installation and checks

Place this directory next to the existing sibling Lean packages listed in
`lakefile.toml` at the compatible refactor revision. Do not install binary
objects from evidence archives. Use Lean 4.36.0. From this directory:

```sh
python3 verify-source-manifest.py
lake update
lake build OperationalController
lake env lean --trust=0 -j1 -DElab.async=false -DwarningAsError=true -M3000 tests/Endpoints.lean
lake env lean --trust=0 -j1 -DElab.async=false -DwarningAsError=true -M3000 tests/TicketRegression.lean
```

The local relative dependency lock and configured package target are
checked against the selected source closure. The three helper packages use
small support roots; the existing public package roots are unchanged.
The canonical nominal roof lemma is imported from source-proof-transport,
not redeclared in the controller. All proof files, including reused
providers, are published in source form.

The source manifest names exact implementation owners and direct canonical
imports, with SHA-256 source identities for reproducibility. No generated
objects or unrelated experiments are distributed. See the repository
license and cite the associated results with their listed authors.

An ordinal-analysis adapter can link these exact native endpoints in
`ordinal-analysis-adapters/README.md` as a theory-specific actual
automatic guarded controller payment/count/ownership row. Do not convert
this to a proof-only uniform finite-bound or sharp ordinal-rank claim.
An adapter instance of a neutral HistoryAccounting interface requires its
precise execution and bound hypotheses; the native row is the honest
initial integration until that typed adapter is checked.

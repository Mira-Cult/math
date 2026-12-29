import SourceProofTransport.Lazy.StockLazyUnified

set_option warningAsError true

namespace StockLazyUnifiedBad
open Z3Source RichGentzen RichGentzen.Signed RichGentzen.Internal StockIndexedCutTree
open StockTheoryLeafEnvelope (Root)
open StockLazyUnified
open StockArithmeticTerminal (bad badRoof badNegative)

inductive Next (R : Root) (k : Nat) where
  | readySource {C : Frame} : Cmd R k C → badRoof (bracket C) = true → Next R k
  | readyMaterial {C : Frame} : StockReadyAll.Cmd k C → badRoof (bracket C) = true → Next R k
  | selectedMaterial {C : Frame} : StockLazyRun.Demand R k C →
      badRoof (bracket C) = true → Next R k
  | hold {C : Frame} : Action R k C → badRoof (bracket C) = true → Next R k
  | outside : Site → Next R k

theorem noBadFresh {R : Root} {k : Nat} {C : Frame}
    (q : StockLazyQuantRun.FreshAction R k C) : badRoof (bracket C) ≠ true := by
  intro h
  have impossible := badNegative h q.focus.mem
  change false = true at impossible
  contradiction

/-- All genuine open AndF frontiers select without realizing either
sibling. Unsupported held constructors remain at their exact original
state; the result never upgrades a refusal to a progress theorem. -/
def choose {R : Root} {k : Nat} {C : Frame}
    (a : Action R k C) (o : badRoof (bracket C) = true) : Next R k :=
  match a with
  | .go j => .readySource j o
  | .ready j => let b := StockReadyAll.badNext j o; .readyMaterial b.2.1 b.2.2
  | .scopedFresh p => False.elim (noBadFresh p o)
  | .directFork p =>
    let s := p.badJob o
    .readySource (.route s.1.2.2) s.2
  | .dualFork p => False.elim (p.noBadHere o)
  | .prior p =>
    match StockLazyRun.badChoose p o with
    | .pending _ c o => .readySource (.prior c) o
    | .selected _ q o => .selectedMaterial q o
    | .outside site => .outside site
  | .held _ _ _ _ | .heldRoute _ | .existential _ _ | .specialization _ _ | .defer _ _ =>
    .hold a o

def next {R : Root} {k : Nat} {C : Frame}
    (hk : 1 < k) (j : Cmd R k C) (o : badRoof (bracket C) = true) : Next R k :=
  choose (StockLazyUnified.next hk j) o

theorem fork_exact {R : Root} {k : Nat} {C F : Frame} {site : Site} {a b : E}
    (p : StockLazyRouteFork.Fork R k C F site 0 a b) (o : badRoof (bracket C) = true) :
    choose (.directFork p) o = .readySource (.route (p.badJob o).1.2.2) (p.badJob o).2 := rfl

#print axioms choose
end StockLazyUnifiedBad

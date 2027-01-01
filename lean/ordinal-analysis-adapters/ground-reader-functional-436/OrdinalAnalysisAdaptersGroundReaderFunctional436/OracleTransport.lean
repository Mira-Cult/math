import OrdinalAnalysisAdaptersGroundReaderFunctional436.BoundedForms
/-! Compositional replacement of the single relative oracle by an actual
relative PR operation, and the exact graph-membership oracle of a stream. -/
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false
namespace Ground.RelativeFrontend
open Aperture.Bridge Aperture.Batch
open Ground.Small.Op

def withOracle (q : RTerm) : {n : Nat}→RPR n→RPR n
  | _,.zero=>.zero
  | _,.succ=>.succ
  | _,.proj i=>.proj i
  | _,.ask=>q
  | _,.comp a bs=>.comp (withOracle q a) (fun i=>withOracle q (bs i))
  | _,.recN a b=>.recN (withOracle q a) (withOracle q b)

theorem withOracleExact (q : RTerm) {n : Nat} (p : RPR n)
    (f : Oracle) (xs : Fin n→Nat) :
    (withOracle q p).eval f xs=p.eval (val q f) xs := by
  induction p with
  | zero | succ | proj=>rfl
  | ask=>
    change q.eval f xs=val q f (xs 0)
    unfold val
    congr
    funext i
    exact Fin.cases rfl (fun j=>Fin.elim0 j) i
  | comp a b ih jh=>simp only [withOracle,RPR.eval,ih,jh]
  | recN a b ih jh=>simp only [withOracle,RPR.eval,ih,jh]

/-- Addresses contain the set name followed by a Cantor-coded graph
record; set zero is the graph of the actual stream, other names are
empty. No new unbounded search or external stream query is added. -/
def graphOracle : RTerm :=
  let z := right (.proj 0 : RTerm)
  pick (left (.proj 0))
    (eqCode (app .ask (left z)) (right z)) one

theorem graphOracleExact (f : Oracle) (X i y : Nat) :
    val graphOracle f (encode X (encode i y))=0 ↔ X=0 ∧ f i=y := by
  unfold graphOracle val
  rw [evPick,evLeft]
  change (if (decode (encode X (encode i y))).1=0 then _ else _)=0 ↔ _
  rw [decoded]
  by_cases h : X=0
  · subst X
    simp only [ite_true,true_and]
    change val (eqCode (app .ask (left (right (.proj 0)))) (right (right (.proj 0)))) f (encode 0 (encode i y))=0 ↔ _
    rw [eqCodeExact]
    unfold val
    rw [evApp,evLeft,evRight,evRight,evRight]
    change f (decode (decode (encode 0 (encode i y))).2).1 = (decode (decode (encode 0 (encode i y))).2).2 ↔ f i=y
    simp [decoded]
  · simp only [h,ite_false,false_and]
    simp [Ground.Small.Op.one,app,RPR.eval,cons,Fin.cases_zero,Fin.cases_succ]

theorem graphSetExact (f : Oracle) (i y : Nat) :
    oracleSets (val graphOracle f) 0 (encode i y) ↔ f i=y := by
  unfold oracleSets
  rw [graphOracleExact]
  simp
#print axioms withOracleExact
#print axioms graphOracleExact
end Ground.RelativeFrontend

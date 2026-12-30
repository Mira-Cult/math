import StockModelStaticBinary
import StockSponsorSourceCompiler

/-! The real all-29 Plan compiler is exactly this bounded coded stack in
every PRA model. The equation itself does not assert how a case ends. -/
set_option autoImplicit false
set_option warningAsError true
namespace Aperture.PRA.StockModelOriginalCompiler
open Bridge Code
open StockSponsor.Static
open StockModelStaticPlanTick (launch)
variable {M : Type} [Ops M] [Model M]

def network := Rules.allRules.term

def quota (x : M) := at1 (period network.bound) (S (F x))

theorem exact (x : M) :
    at1 planPR x = G (run (tick network.entry network.turn)
      (quota x) (launch network.entry x Z)) := by
  let v := push x Fin.elim0
  have v0 : v 0 = x := rfl
  have z0 : eval (Aperture.Code.constant 0) v = Z := Equations.zero _
  change eval planPR v = _
  change eval (Code.right (two (StockIndexedUnifiedPRScaffold.iteratePR
      (tick network.entry network.turn)) (one (period network.bound) (inc (one first (.proj 0))))
      (pair (consCode network.entry (constant 0)) (constant 0)))) v = _
  unfold Code.right Code.consCode
  simp only [oneE,twoE,incE,pairE,Equations.proj,v0,fE,gE,z0]
  rfl

theorem binary_result (x childL childR keepL keepR l r out nL nR : M)
    (askL : at1 network.turn (pairN (at1 network.entry x) Z) = pairN (S childL) keepL)
    (gotL : run (tick network.entry network.turn) nL
      (launch network.entry childL (consN keepL Z)) = pairN (consN keepL Z) l)
    (askR : at1 network.turn (pairN keepL l) = pairN (S childR) keepR)
    (gotR : run (tick network.entry network.turn) nR
      (launch network.entry childR (consN keepR Z)) = pairN (consN keepR Z) r)
    (finish : at1 network.turn (pairN keepR r) = pairN Z out)
    (room : StockModelStaticBinary.cost nL nR ≤ₚ quota x) :
    at1 planPR x = out := by
  rw [exact,StockModelStaticBinary.padded _ _ _ _ _ _
    (StockModelStaticBinary.exact _ _ _ _ _ _ _ _ _ _ _ _ _ askL gotL askR gotR finish) room,
    sndPair]

#print axioms exact
#print axioms binary_result
end Aperture.PRA.StockModelOriginalCompiler

import StockModelStaticPlanTick

/-! Two-child local summary for the historical static compiler. Earlier
children are executed under their actual saved continuations. The end
result is not supplied as a substitute for either computation. -/
set_option autoImplicit false
set_option warningAsError true
namespace Aperture.PRA.StockModelStaticBinary
open Bridge Code
open StockSponsor.Static (tick)
open StockModelStaticPlanTick (launch called returned)
variable {M : Type} [Ops M] [Model M]

def cost (l r : M) := S (l ⊕ₚ S (r ⊕ₚ O))

theorem exact (entry turn : PR 1) (x k childL childR keepL keepR l r out nL nR : M)
    (askL : at1 turn (pairN (at1 entry x) Z) = pairN (S childL) keepL)
    (gotL : run (tick entry turn) nL (launch entry childL (consN keepL k)) =
      pairN (consN keepL k) l)
    (askR : at1 turn (pairN keepL l) = pairN (S childR) keepR)
    (gotR : run (tick entry turn) nR (launch entry childR (consN keepR k)) =
      pairN (consN keepR k) r)
    (finish : at1 turn (pairN keepR r) = pairN Z out) :
    run (tick entry turn) (cost nL nR) (launch entry x k) = pairN k out := by
  let T := tick entry turn
  have t1 : at1 T (launch entry x k) = launch entry childL (consN keepL k) :=
    called entry turn _ _ _ _ _ askL
  have t2 : at1 T (pairN (consN keepL k) l) = launch entry childR (consN keepR k) :=
    called entry turn _ _ _ _ _ askR
  have t3 : at1 T (pairN (consN keepR k) r) = pairN k out :=
    returned entry turn _ _ _ _ finish
  have step (v s : M) : run T (S v) s = run T v (at1 T s) := by
    have eq : O ⊕ₚ v = S v := by rw [O,addSucc,addZero]
    rw [← eq,runPlus,O,runS,runZ]
  change run T (cost nL nR) (launch entry x k) = _
  rw [cost,step,t1,runPlus,gotL,step,t2,runPlus,gotR,O,runS,runZ,t3]

/-- Padding is safe only at a top-level result with no live caller.
A nested result must use its measured first-return index. -/
theorem padded (entry turn : PR 1) (start out n bound : M)
    (done : run (tick entry turn) n start = pairN Z out) (fits : n ≤ₚ bound) :
    run (tick entry turn) bound start = pairN Z out := by
  have h := invSub _ _ fits
  conv => lhs; rw [← h,runPlus,done,StockModelStaticPlanTick.idle_until]

#print axioms exact
#print axioms padded
end Aperture.PRA.StockModelStaticBinary

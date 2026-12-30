import StockModelOriginalCompiler
import StockSponsorPRACoding

/-! Source compiler's real budget recurrence in arbitrary PRA models.
For Cut's two calls, prior lower proof-code budgets fit the exact
constant-overhead historical call/return sequence. -/
set_option autoImplicit false
set_option warningAsError true
namespace Aperture.PRA.StockModelStaticQuota
open Bridge Code
open StockSponsor.Static (period)
open StockIndexedUnifiedPRBadTest (times)
open StockModelOriginalCompiler (network quota)
open StockModelStaticBinary (cost)
variable {M : Type} [Ops M] [Model M]

theorem times_zero (a : M) : at2 times Z a = Z := by
  unfold at2 times
  rw [Equations.recZ,Equations.zero]

theorem times_succ (n a : M) :
    at2 times (S n) a = a ⊕ₚ at2 times n a := by
  unfold at2 times
  rw [Equations.recS,twoE,Equations.proj,Equations.proj]
  change at2 times n a ⊕ₚ a = a ⊕ₚ at2 times n a
  exact addComm _ _

theorem times_two_lower (b : Nat) (enough : 2 ≤ b) (x : M) :
    x ⊕ₚ x ≤ₚ at2 times (lit b) x := by
  induction b with
  | zero => omega
  | succ b ih =>
    cases b with
    | zero => omega
    | succ b =>
      cases b with
      | zero =>
        change x ⊕ₚ x ≤ₚ at2 times (S (S Z)) x
        rw [times_succ,times_succ,times_zero,addZ]
        exact leR _
      | succ b =>
        change x ⊕ₚ x ≤ₚ at2 times (S (lit (b+2))) x
        rw [times_succ]
        exact leTrans (ih (by omega)) (leParts' _ _)

theorem period_succ (b : Nat) (n : M) :
    at1 (period b) (S n) = S (at2 times (lit b) (S (at1 (period b) n))) := by
  unfold at1 period
  rw [Equations.recS,incE,twoE,incE,Equations.proj]
  rw [constE]
  rfl

theorem period_mono (b : Nat) (good : 2 ≤ b) (x y : M) (le : x ≤ₚ y) :
    at1 (period b) x ≤ₚ at1 (period b) y := by
  have h (d : M) : at1 (period b) x ≤ₚ at1 (period b) (x ⊕ₚ d) := by
    refine Model.induction (fun i => at1 (period b) x ≤ₚ at1 (period b) (x ⊕ₚ i))
      (by unfold at1 LEq; pra_matrix) ?_ ?_ d
    · rw [addZ]; exact leR _
    · intro j ih
      rw [addS,period_succ]
      let p := at1 (period b) (x ⊕ₚ j)
      have a : p ≤ₚ S p ⊕ₚ S p := leTrans (leStep _) (leParts _ _)
      exact leTrans ih (leTrans (leTrans a (times_two_lower b good (S p))) (leStep _))
  have e := h (y ⊖ₚ x)
  rw [invSub _ _ le] at e
  exact e

theorem two_room (parent left right nL nR : M) (b : Nat) (good : 2 ≤ b)
    (lr : S left ≤ₚ parent) (rr : S right ≤ₚ parent)
    (l : nL ≤ₚ at1 (period b) (S left)) (r : nR ≤ₚ at1 (period b) (S right)) :
    cost nL nR ≤ₚ at1 (period b) (S parent) := by
  let h := at1 (period b) parent
  have a : nL ≤ₚ h := leTrans l (period_mono b good _ _ lr)
  have z : nR ≤ₚ h := leTrans r (period_mono b good _ _ rr)
  unfold cost
  rw [period_succ]
  apply leSucc
  apply leTrans (leAddLeft nL (leSucc (leAddRight z O)))
  apply leTrans (leAddRight a _)
  have e : S (h ⊕ₚ (h ⊕ₚ O)) = S h ⊕ₚ S h := by
    unfold O
    rw [show h ⊕ₚ S Z = S h by rw [addS,addZ],addS,addS,addSucc]
  rw [addS,e]
  exact times_two_lower b good (S h)

#print axioms two_room
end Aperture.PRA.StockModelStaticQuota

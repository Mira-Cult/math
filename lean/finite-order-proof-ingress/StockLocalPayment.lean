import StockModelPairSplitPay

/-! Use the two-unit exact arithmetic in the unchanged original
seed-indexed comparator. The premise is a genuine anchored price at the
current point, not a successful future run or all-model consistency. -/
set_option autoImplicit false
set_option warningAsError true
namespace Aperture.PRA.StockLocalPayment
open StockSponsor.PRA (withdrawM withdrawM_add_some exact_residual_M exact_order_M withdrawM_live_le)
open StockSponsor.Number (closedPR)
open StockSponsorOriginalRawProof (provesPR)
open StockSponsorSeedDomain (lessPR certifiedPR)
open StockModelPairSplitPay (presented handed resumed)
variable {M : Type} [Ops M] [Model M]

/-- Price-side exact local derivation, deliberately separate from
the scope/authority evidence that a concrete source step may issue it. -/
structure Window (units before after : M) : Prop where
  exactSpend : withdrawM units before = S after

theorem join_prefix {n m b c d : M} (anchored : withdrawM n b = S c) (step : Window m c d) :
    withdrawM (n ⊕ₚ m) b = S d :=
  (withdrawM_add_some anchored).trans step.exactSpend

theorem comparison {p n m c d i j : M}
    (accept : at1 provesPR p = O) (anchored : withdrawM n (at1 closedPR p) = S c)
    (step : Window m c d) (strict : i <ₚ j) (inside : j ≤ₚ n ⊕ₚ m) :
    at2 lessPR (at2 certifiedPR p j) (at2 certifiedPR p i) = O := by
  apply (exact_order_M p i j accept).mpr
  refine ⟨strict,withdrawM_live_le inside ?_⟩
  rw [join_prefix anchored step]
  exact Equations.nz _

theorem pair_two (P g l r : M) (valid : P ≠ Z) :
    Window (lit 2) (presented P g l r) (resumed P g l r) :=
  ⟨StockModelPairSplitPay.two P g l r valid⟩

theorem pair_adjacent (p n P g l r : M)
    (accept : at1 provesPR p = O) (valid : P ≠ Z)
    (anchored : withdrawM n (at1 closedPR p) = S (presented P g l r)) :
    withdrawM (S n) (at1 closedPR p) = S (handed P g l r) ∧
    withdrawM (S (S n)) (at1 closedPR p) = S (resumed P g l r) ∧
    at2 lessPR (at2 certifiedPR p (S n)) (at2 certifiedPR p n) = O ∧
    at2 lessPR (at2 certifiedPR p (S (S n))) (at2 certifiedPR p (S n)) = O := by
  have a1 : n ⊕ₚ O = S n := by rw [O,addS,addZ]
  have a2 : n ⊕ₚ lit 2 = S (S n) := by
    change n ⊕ₚ S O = _
    rw [addS,a1]
  have j1 : withdrawM (S n) (at1 closedPR p) = S (handed P g l r) := by
    rw [← a1,withdrawM_add_some anchored,StockSponsor.PRA.withdrawM_one]
    exact StockModelPairSplitPay.pass_pair _ _ _ _
  have j2 : withdrawM (S (S n)) (at1 closedPR p) = S (resumed P g l r) := by
    rw [← a2]
    exact join_prefix anchored (pair_two P g l r valid)
  refine ⟨j1,j2,(exact_residual_M p n accept).mpr ?_,(exact_residual_M p (S n) accept).mpr ?_⟩
  · rw [j1]; exact Equations.nz _
  · rw [j2]; exact Equations.nz _

theorem family_three (P g q : M) :
    Window (lit 3) (StockModelFamilyPay.app
      (StockModelFamilyPay.send (StockModelFamilyPay.fn P g)) (StockModelFamilyPay.send q))
      (at2 StockSponsor.Number.fillPR P (consN q g)) :=
  ⟨StockModelFamilyPay.three P g q⟩

#print axioms comparison
#print axioms pair_adjacent
#print axioms family_three
end Aperture.PRA.StockLocalPayment


import OriginalSeedRecoder.Arithmetic.PRALoop

/-! The stock-specific local simulation is not assumed to be a theorem.
This is the generic all-PRA-model arithmetic part that consumes it: a
bounded quiet scan cannot exhaust by exhausting a decreasing Nat debt. -/
set_option autoImplicit false
set_option warningAsError true
namespace Aperture.PRA.StockQuiet
open Bridge Code
variable {M : Type} [Ops M] [Model M]

def freeze (charge next : PR 1) : PR 1 :=
  chooseZero (one charge (.proj 0)) (one next (.proj 0)) (.proj 0)

def scan (charge next : PR 1) (i c : M) := run (freeze charge next) i c

theorem freeze_eval (charge next : PR 1) (c : M) :
    at1 (freeze charge next) c = cond (at1 charge c) (at1 next c) c := by
  unfold at1 freeze
  rw [chooseE,oneE,oneE,Equations.proj]
  rfl

/-- The zero-charge branch of the sought exact state invariant, in an
arbitrary PRA model. The actual source and proof-provider-specific work
is discharging this on the canonical numerical state, not the lemma. -/
structure ZeroLaw (ok charge next debt price : PR 1) : Prop where
  preserve : ∀ c : M, at1 ok c = O → at1 charge c = Z → at1 ok (at1 next c) = O
  decrease : ∀ c : M, at1 ok c = O → at1 charge c = Z → at1 debt (at1 next c) <ₚ at1 debt c
  equalPrice : ∀ c : M, at1 ok c = O → at1 charge c = Z → at1 price (at1 next c) = at1 price c

theorem scan_eq (ok charge next debt price : PR 1)
    (L : ZeroLaw (M:=M) ok charge next debt price)
    (c : M) (valid : at1 ok c = O) (i : M) :
    at1 ok (scan charge next i c) = O ∧
    at1 price (scan charge next i c) = at1 price c ∧
    (at1 charge (scan charge next i c) = Z →
      at1 debt (scan charge next i c) ⊕ₚ i ≤ₚ at1 debt c) := by
  refine Model.induction (fun i =>
    at1 ok (scan charge next i c) = O ∧
    at1 price (scan charge next i c) = at1 price c ∧
    (at1 charge (scan charge next i c) = Z →
      at1 debt (scan charge next i c) ⊕ₚ i ≤ₚ at1 debt c)) ?_ ?_ ?_ i
  · unfold scan LEq
    pra_matrix
  · unfold scan
    rw [runZ,addZ]
    exact ⟨valid,rfl,fun _ => leR _⟩
  · intro i old
    have eq : scan charge next (S i) c =
        cond (at1 charge (scan charge next i c))
          (at1 next (scan charge next i c)) (scan charge next i c) := by
      unfold scan
      rw [runS,freeze_eval]
    rw [eq]
    by_cases h : at1 charge (scan charge next i c) = Z
    · rw [h,condZ]
      refine ⟨L.preserve _ old.1 h,(L.equalPrice _ old.1 h).trans old.2.1,fun _ => ?_⟩
      have drop : S (at1 debt (at1 next (scan charge next i c))) ≤ₚ
          at1 debt (scan charge next i c) := L.decrease _ old.1 h
      rw [addS,← addSucc]
      exact leTrans (leAddRight drop i) (old.2.2 h)
    · rw [condNZ h]
      exact ⟨old.1,old.2.1,fun e => False.elim (h e)⟩

theorem paid_after_scan (ok charge next debt price : PR 1)
    (L : ZeroLaw (M:=M) ok charge next debt price)
    (c : M) (valid : at1 ok c = O) :
    let u := scan charge next (S (at1 debt c)) c
    at1 ok u = O ∧ at1 price u = at1 price c ∧ at1 charge u ≠ Z := by
  intro u
  have h := scan_eq ok charge next debt price L c valid (S (at1 debt c))
  refine ⟨h.1,h.2.1,fun zero => ?_⟩
  have bound := h.2.2 zero
  have impossible : at1 debt c <ₚ at1 debt c :=
    leTrans (leParts' (at1 debt u) (S (at1 debt c))) bound
  exact notLT _ impossible

#print axioms scan_eq
#print axioms paid_after_scan
end Aperture.PRA.StockQuiet

import ApertureTierSeal
import ApertureTierProofOmega
import ApertureTwoColour

/-! Numerical observations, not physical traces. Every proof-generated
ordinary descent has its original tree at the bounded and closed kind. -/
namespace Aperture.Tier.Prune
open Tree Descent
open Source.Target (Input typed gradeEq gradeBound widthEq budget tree exactCeiling orderCap)

def Spectrum (g : Nat) (t : Tree Nat) : Prop :=
  ∃ m : Pure.T, Nonempty (Seed g m) ∧ ∀ s, Pure.Sees m s ↔ s = t

variable {g n : Nat} (i : Input n) {t : Tree Nat}

theorem represents (e : (budget i).1 ≤ g) : Spectrum g (tree i false) := by
  have active := Nat.le_trans (Nat.le_of_eq (gradeEq i)) e
  refine ⟨_,⟨seed (typed i).proof active⟩,?_⟩
  exact (bounded (typed i).proof active (Nat.le_of_eq (widthEq i))).2.2.1

theorem fixedOrder (hn : 3 ≤ n) (E : Order)
    (same : ∀ y x, Bridge.test i.code y x = 1 ↔ E.lt y x) :
    Spectrum (n-2) (descent E) := by
  rw [← (orderCap i E same).1,← exactCeiling n hn]
  exact represents i (gradeBound i)

theorem paid (h : Spectrum g t) : ∃ d, t ≼ Graded.cap g d false := by
  obtain ⟨_,⟨k⟩,eq⟩ := h
  let D := k.forget.erase
  have obs := (eq t).mpr rfl
  have gate := bounded D k.forget.grade (Nat.le_refl _)
  exact ⟨_,(gate.2.2.1 _).mp obs |>.symm ▸ gate.2.2.2.1⟩

theorem two (h : Spectrum 1 t) : ∃ d, t ≼ cap d false := by
  obtain ⟨d,p⟩ := paid h
  exact ⟨d,Tree.trans p (TwoColour.caps d false).2⟩

end Aperture.Tier.Prune

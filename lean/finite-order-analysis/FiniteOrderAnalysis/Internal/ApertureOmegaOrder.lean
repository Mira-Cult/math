import Lean.Meta.Tactic.Simp.RegisterCommand
import GradedClocks.Internal.AperturePrimitive
import GradedClocks.Internal.ApertureBatch
import GradedClocks.Internal.AperturePointers
import GradedClocks.Internal.AperturePR
import GradedClocks.Internal.ApertureBridge
import GradedClocks.Internal.ApertureKBAdapter
import GradedClocks.Internal.ApertureHistoryAdapter
import GradedClocks.Internal.ApertureCompare
import GradedClocks.Internal.ApertureRecognizer
import GradedClocks.Internal.ApertureNumeric
import GradedClocks.Internal.ApertureLinkCode
import GradedClocks.Internal.ApertureGradedRank
import GradedClocks.Internal.ApertureGradedLinkCode
import GradedClocks.Internal.ApertureGradedBoxCode
import GradedClocks.Internal.ApertureGradedStateCode
import GradedClocks.Internal.ApertureGradedFaces
import GradedClocks.Internal.ApertureGradedWireCode
import GradedClocks.Internal.ApertureGradedTransition
import GradedClocks.Internal.ApertureOrder
import GradedClocks.Internal.ApertureGradedRecognizer
import GradedClocks.Internal.ApertureWideMap
import GradedClocks.Internal.ApertureWideStep
import GradedClocks.Internal.ApertureWideKernel
import GradedClocks.Internal.ApertureWideProgram
import GradedClocks.Internal.ApertureWideDual
import GradedClocks.Internal.ApertureWideDualKernel
import GradedClocks.Internal.ApertureWideOmega
import FiniteOrderAnalysis.Internal.ApertureHeightHorizon

/-! A countable sum with no maximum. Every natural is used; invalid
histories are the initial part of their own grade, not a global part. -/
namespace Aperture.Levels.Omega
open Tree Descent Bridge Batch Graded.Wide

def earlier (g : Nat → Nat) (y x : Nat) :=
  (decode y).1 < (decode x).1 ∨
  (decode y).1 = (decode x).1 ∧
    (historyOrder (g (decode x).1 + 1)).lt (decode y).2 (decode x).2

theorem atIndex (g : Nat → Nat) (r y s x : Nat) :
    earlier g (encode r y) (encode s x) ↔
      r < s ∨ r = s ∧ (historyOrder (g s+1)).lt y x := by
  simp only [earlier,decoded]

theorem wellFounded (g : Nat → Nat) : WellFounded (earlier g) := by
  have p : ∀ r x, Acc (earlier g) (encode r x) := by
    intro r
    induction r using Nat.strongRecOn with
    | ind r old =>
      intro x
      induction x using (historyOrder (g r+1)).wf.induction with
      | h x ih =>
        apply Acc.intro
        intro y h
        rw [←encoded y] at h ⊢
        rcases (atIndex _ _ _ _ _).mp h with s|⟨e,t⟩
        · exact old _ s _
        · rw [e]; exact ih _ t
  exact ⟨fun x => encoded x ▸ p (decode x).1 (decode x).2⟩

theorem transitive {g : Nat → Nat} {x y z : Nat}
    (p : earlier g x y) (q : earlier g y z) : earlier g x z := by
  rcases p with h|⟨e,h⟩ <;> rcases q with t|⟨f,t⟩
  · exact Or.inl (Nat.lt_trans h t)
  · exact Or.inl (f ▸ h)
  · exact Or.inl (e.symm ▸ t)
  · rw [f] at h
    exact Or.inr ⟨e.trans f,(historyOrder _).trans h t⟩

theorem linear (g : Nat → Nat) (x y : Nat) : x = y ∨ earlier g x y ∨ earlier g y x := by
  rcases Nat.lt_trichotomy (decode x).1 (decode y).1 with e|e|e
  · exact Or.inr (Or.inl (Or.inl e))
  · rcases (historyOrder (g (decode y).1 + 1)).total (decode x).2 (decode y).2 with h|h|h
    · exact Or.inl ((encoded x).symm.trans (by rw [e,h,encoded]))
    · exact Or.inr (Or.inl (Or.inr ⟨e,h⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨e.symm,by rw [e]; exact h⟩))
  · exact Or.inr (Or.inr (Or.inl e))

noncomputable def blocks (g : Nat → Nat) : Order where
  lt := earlier g
  test := fun _ _ => Classical.propDecidable _
  irrefl := fun _ h => Or.elim h (Nat.lt_irrefl _)
    (fun t => (historyOrder _).irrefl _ t.2)
  trans := transitive
  total := linear g
  wf := wellFounded g

noncomputable def rootless : Order := blocks id

def verdict (g : Nat → Nat) (y x : Nat) :=
  if (decode y).1 < (decode x).1 then 1
  else if (decode y).1 = (decode x).1 then
    test (program (g (decode x).1+1)) (decode y).2 (decode x).2
  else 0

theorem decidesBlock (g : Nat → Nat) (y x : Nat) :
    verdict g y x = if (blocks g).lt y x then 1 else 0 := by
  unfold verdict
  by_cases t : (decode y).1 < (decode x).1
  · rw [ite_eq_left t,ite_eq_left (show (blocks g).lt y x from Or.inl t)]
  rw [ite_eq_right t]
  by_cases e : (decode y).1 = (decode x).1
  · rw [ite_eq_left e,decides]
    by_cases b : (historyOrder (g (decode x).1+1)).lt (decode y).2 (decode x).2
    · rw [ite_eq_left b,ite_eq_left (show (blocks g).lt y x from Or.inr ⟨e,b⟩)]
    · rw [ite_eq_right b,ite_eq_right (show ¬(blocks g).lt y x from
        fun h => b (Or.resolve_left h t).2)]
  · rw [ite_eq_right e,ite_eq_right (show ¬(blocks g).lt y x from
      fun h => e (Or.resolve_left h t).1)]

theorem agrees : Represents Graded.Wide.rootless rootless :=
  fun y x => (rootlessSpec y x).trans (decidesBlock id y x)

theorem descends {E F : Order} (k : Nat → Nat)
    (h : ∀ {y x}, E.lt y x → F.lt (k y) (k x)) : descent E ≼ descent F := by
  intro x
  refine ⟨k x,?_⟩
  induction x using E.wf.induction with
  | h x ih =>
    rw [checkEq E,checkEq F]
    intro y
    refine ⟨k y,?_⟩
    dsimp only
    by_cases e : E.lt y x
    · rw [ite_eq_left e,ite_eq_left (h e)]; exact ih _ e
    · rw [ite_eq_right e]; trivial

theorem slice (r : Nat) : descent (historyOrder (r+1)) ≼ descent rootless :=
  descends (encode r) fun h => (atIndex id _ _ _ _).mpr (Or.inr ⟨rfl,h⟩)

end Aperture.Levels.Omega

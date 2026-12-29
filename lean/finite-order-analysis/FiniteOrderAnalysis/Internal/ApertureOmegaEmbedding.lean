import FiniteOrderAnalysis.Internal.ApertureOmegaHorizon
import FiniteOrderAnalysis.Internal.ApertureWidePrefix

/-! The graded comparison embeds every presented relation in a single
computed slice. Finite cutoffs already require the stated ceiling. -/
namespace Aperture.Levels.Omega
open Tree Descent Bridge Batch Z3Source Tier.Source

theorem sameSlice (r d y x : Nat) :
    test Graded.Wide.rootless (encode r (test Graded.Wide.rowCode d y))
      (encode r (test Graded.Wide.rowCode d x)) =
    test (Graded.Code.program (r+1) d) y x := by
  rw [Graded.Wide.rootlessSpec]
  simp only [decoded,Nat.lt_irrefl,ite_false,ite_true,Graded.Wide.fixedSlice]

theorem embedAt {k : Nat} (kg : 3 ≤ k) (i : Present k) :
    let m := i.toInput
    ∃ f, Graded.Raw.Lifted (Target.program m) (Target.fits m) (order i) (k-2) f ∧
      ∀ y x, test Graded.Wide.rootless
        (encode (k-3) (test Graded.Wide.rowCode (Target.budget m).2 (KB.pack (f y))))
        (encode (k-3) (test Graded.Wide.rowCode (Target.budget m).2 (KB.pack (f x)))) =
        test i.code y x := by
  obtain ⟨f,w,h⟩ := embed kg i
  refine ⟨f,w,fun y x => ?_⟩
  rw [sameSlice,show k-3+1=k-2 by omega]
  exact h y x

theorem clipSharp (m n : Nat) :
    (∃ q : Pf, infer (Ctx.empty n) q = some ⟨[],[WO (Formula.formula (clip m))]⟩) ↔
    m+4 ≤ n := by
  constructor
  · rintro ⟨q,h⟩
    apply Classical.byContradiction
    intro low
    let i : Target.Input (m+3) := ⟨_,q,Support.liftCheck h (by omega)⟩
    have u := (upper (by omega) i _ (representsClip m) true).2
    have v := (levelSpec (m+3) true _).mp (Tree.refl _) (Target.budget i).2
    have w : descent (Graded.Wide.historyOrder (m+1)) ≼ descent (blocks (cut m)) := by
      refine descends (encode m) ?_
      intro y x e
      apply (atIndex _ _ _ _ _).mpr
      exact Or.inr ⟨rfl,by rw [cut,ite_eq_left (Nat.le_refl _)]; exact e⟩
    exact wholeBlock m true (Tree.trans w (Tree.trans u v))
  · intro h
    obtain ⟨q,t⟩ := clipStock m
    exact ⟨q,Support.liftCheck t h⟩

theorem allPositions (t : Tree Nat) (full : Bool) :
    Earlier t (horizon full) ↔ ∃ x, Same t (position rootless x) := by
  rw [← initial]
  exact ⟨fun e u => e (Tree.trans (exactRootless full).2 u),
    fun e u => e (Tree.trans (exactRootless full).1 u)⟩

end Aperture.Levels.Omega

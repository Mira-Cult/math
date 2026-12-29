import FiniteOrderAnalysis.Internal.ApertureOmegaAlong
import FiniteOrderAnalysis.Internal.ApertureOmegaEmbedding

/-! An actual copy of the finite sum through m, using all natural
codes bijectively. No repetitions after the last block. -/
namespace Aperture.Levels.Omega
open Tree Descent Bridge Batch Z3Source Tier.Source

def fold (m x : Nat) :=
  if (decode x).1 < m then x else
    encode m (encode ((decode x).1 - m) (decode x).2)

def unfoldAt (m x : Nat) :=
  if (decode x).1 < m then x else
    encode (m + (decode (decode x).2).1) (decode (decode x).2).2

theorem inRange (m x : Nat) : (decode (fold m x)).1 ≤ m := by
  unfold fold
  split
  · exact Nat.le_of_lt (by assumption)
  · rw [decoded]; exact Nat.le_refl _

theorem leftInv (m x : Nat) : unfoldAt m (fold m x) = x := by
  by_cases e : (decode x).1 < m
  · rw [fold,ite_eq_left e,unfoldAt,ite_eq_left e]
  rw [fold,ite_eq_right e,unfoldAt]
  simp only [decoded,Nat.lt_irrefl,ite_false,Nat.add_sub_of_le (Nat.le_of_not_gt e),encoded]

theorem rightInv {m x : Nat} (e : (decode x).1 ≤ m) : fold m (unfoldAt m x) = x := by
  rcases Nat.eq_or_lt_of_le e with h|h
  · rw [unfoldAt,ite_eq_right (by omega),fold]
    simp only [decoded,Nat.not_lt_of_ge (Nat.le_add_right m _),ite_false,
      Nat.add_sub_cancel_left,encoded]
    rw [←h,encoded]
  · rw [unfoldAt,ite_eq_left h,fold,ite_eq_left h]

def foldCode (m : Nat) : PR 1 :=
  let a : PR 1 := Code.one Code.first (.proj 0)
  let b : PR 1 := Code.one Code.second (.proj 0)
  let t : PR 1 := Code.constant m
  Code.ltIf a t (.proj 0) (Code.pair t (Code.pair (Code.sub a t) b))

theorem foldExact (m x : Nat) : Code.unary (foldCode m) x = fold m x := by
  unfold Code.unary foldCode
  simp only [Code.runLt,Code.runPair,Code.runSub,Code.runOne,
    Code.runFirst,Code.runSecond,Code.runConstant]
  rfl

noncomputable def front (m : Nat) : Order where
  lt y x := rootless.lt (fold m y) (fold m x)
  test _ _ := rootless.test _ _
  irrefl _ := rootless.irrefl _
  trans h t := rootless.trans h t
  total y x := by
    rcases rootless.total (fold m y) (fold m x) with h|h|h
    · exact Or.inl (by simpa only [leftInv] using congrArg (unfoldAt m) h)
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)
  wf := InvImage.wf (fold m) rootless.wf

def prefixCode (m : Nat) := along (clip m) (foldCode m)

theorem prefixAgree (m : Nat) : Represents (prefixCode m) (front m) := by
  intro y x
  rw [prefixCode,alongEval,foldExact,foldExact,representsClip]
  by_cases e : (front m).lt y x
  · rw [ite_eq_left e,ite_eq_left ((clipSame (inRange m x) _).mp e)]
  · rw [ite_eq_right e,ite_eq_right (mt (clipSame (inRange m x) _).mpr e)]

theorem prefixStock (m : Nat) :
    ∃ q : Pf, infer (Ctx.empty (m+4)) q =
      some ⟨[],[WO (Formula.formula (prefixCode m))]⟩ := by
  apply (Names.iffStock _ (by omega)).mpr
  intro M
  exact Names.Mixed.Numerics.Cut.pull (by omega)
    ((Names.iffStock _ (by omega)).mp (clipStock m) M) _

theorem prefixAbove (m : Nat) (full : Bool) :
    Earlier (level (m+3) full) (descent (front m)) := by
  have h : descent (Graded.Wide.historyOrder (m+1)) ≼ descent (front m) := by
    refine descends (fun x => unfoldAt m (encode m x)) ?_
    intro y x e
    change rootless.lt (fold m (unfoldAt m (encode m y))) (fold m (unfoldAt m (encode m x)))
    have r (i) : (decode (encode m i)).1 ≤ m := by rw [decoded]; exact Nat.le_refl _
    rw [rightInv (r _),rightInv (r _)]
    exact (atIndex id _ _ _ _).mpr (Or.inr ⟨rfl,e⟩)
  exact fun t => wholeBlock m full (Tree.trans h t)

theorem prefixBelow (m : Nat) :
    Earlier (descent (front m)) (descent (Graded.Wide.historyOrder (m+2))) := by
  have e : descent (front m) ≼ descent (blocks (cut m)) :=
    descends (fold m) fun {_ x} t => (clipSame (inRange m x) _).mp t
  exact fun h => later m (Tree.trans h e)

theorem prefixSharp (m n : Nat) :
    (∃ q : Pf, infer (Ctx.empty n) q = some ⟨[],[WO (Formula.formula (prefixCode m))]⟩) ↔
    m+4 ≤ n := by
  constructor
  · rintro ⟨q,h⟩
    apply Classical.byContradiction
    intro low
    let i : Target.Input (m+3) := ⟨_,q,Support.liftCheck h (by omega)⟩
    have u := (upper (by omega) i _ (prefixAgree m) true).2
    have v := (levelSpec (m+3) true _).mp (Tree.refl _) (Target.budget i).2
    exact prefixAbove m true (Tree.trans u v)
  · intro h
    obtain ⟨q,t⟩ := prefixStock m
    exact ⟨q,Support.liftCheck t h⟩

end Aperture.Levels.Omega

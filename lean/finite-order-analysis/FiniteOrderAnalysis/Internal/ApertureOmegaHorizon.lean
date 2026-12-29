import FiniteOrderAnalysis.Internal.ApertureOmegaTail
import FiniteOrderAnalysis.Internal.ApertureTelescopeSeparation

/-! Every finite cut is covered by a single later block. The
concatenation itself has exactly the limit rank, on all ℕ. -/
namespace Aperture.Levels.Omega
open Tree Descent Bridge Batch Z3Source Tier.Source
open Names.Mixed.Numerics.Cut (safe)

theorem clipStock (m : Nat) :
    ∃ q : Pf, infer (Ctx.empty (m+4)) q =
      some ⟨[],[WO (Formula.formula (clip m))]⟩ := by
  apply (Names.iffStock _ (by omega)).mpr
  intro M
  apply safe M m
  intro j h
  exact (Names.iffStock _ (by omega)).mp ((sharp j _).mpr (by omega)) M

theorem clipBelow (m : Nat) (full : Bool) :
    Earlier (descent (blocks (cut m))) (level (m+4) full) := by
  obtain ⟨q,h⟩ := clipStock m
  let i : Target.Input (m+4) := ⟨_,q,h⟩
  have c := (upper (by omega) i _ (representsClip m) true).2
  intro rev
  exact properCap (k:=m+4) (by omega) (Target.budget i).2 full (Tree.trans rev c)

theorem wholeBlock (r : Nat) (full : Bool) :
    Earlier (level (r+3) full) (descent (Graded.Wide.historyOrder (r+1))) :=
  fun v => (Graded.Wide.historyStrict (r+1)).2 (Tree.trans v
    (Tree.trans (fullVisible (k:=r+3) (by omega) full true).1 (launchWidth r true).2))

theorem later (m : Nat) :
    Earlier (descent (blocks (cut m))) (descent (Graded.Wide.historyOrder (m+2))) :=
  fun v => clipBelow m true (Tree.trans (wholeBlock (m+1) true).le v)

theorem clipSame {m x : Nat} (e : (decode x).1 ≤ m) (y : Nat) :
    rootless.lt y x ↔ (blocks (cut m)).lt y x := by
  change earlier id y x ↔ earlier (cut m) y x
  unfold earlier
  rw [cut,ite_eq_left e]
  rfl

theorem fixedPrefix (m : Nat) (x : Nat) (e : (decode x).1 ≤ m) :
    check rootless x = check (blocks (cut m)) x := by
  induction x using rootless.wf.induction with
  | h x ih =>
    rw [checkEq,checkEq]
    congr 1
    funext y
    by_cases h : rootless.lt y x
    · rw [ite_eq_left h,ite_eq_left ((clipSame e y).mp h)]
      exact ih _ h (Nat.le_trans (Or.elim h Nat.le_of_lt (fun a => Nat.le_of_eq a.1)) e)
    · rw [ite_eq_right h,ite_eq_right (mt (clipSame e y).mpr h)]

theorem exactRootless (full : Bool) : Same (descent rootless) (horizon full) := by
  constructor
  · intro x
    let m := (decode x).1
    have j := Tree.trans (clipBelow m full).le (atLevel (k:=m+4) (by omega) full)
    rw [fixedPrefix m x (Nat.le_refl _)]
    exact j x
  · apply (horizonSpec full _).mpr
    intro k h
    obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le h
    rw [Nat.add_comm 3 r]
    exact Tree.trans (wholeBlock r full).le (slice r)

theorem exactLaunch (full : Bool) :
    Same (descent rootless) (Graded.capOmega full) :=
  ⟨Tree.trans (exactRootless full).1 (allLaunches full).1,
    Tree.trans (allLaunches full).2 (exactRootless full).2⟩

theorem outside : ¬∃ q, InUnion Graded.Wide.rootless q := by
  rintro ⟨q,h⟩
  exact (within true h agrees).2.2.2.2 (exactRootless true).2

end Aperture.Levels.Omega

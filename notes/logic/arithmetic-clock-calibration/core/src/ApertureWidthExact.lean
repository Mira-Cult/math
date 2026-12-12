import ApertureWidthClose

/-! Exact finite-width restrictions, and a single PR notation at every
fixed level. The proof below concerns the external series of stock
witnesses, not one stock assertion quantifying over its own proofs. -/
namespace Aperture.Levels.Widths
open Tree Descent Bridge Batch Z3Source Tier.Source
open Omega (fold foldCode leftInv rightInv inRange unfoldAt)

noncomputable def front (g m : Nat) : Order where
  lt y x := (widths g).lt (fold m y) (fold m x)
  test _ _ := (widths g).test _ _
  irrefl _ := (widths g).irrefl _
  trans h t := (widths g).trans h t
  total y x := by
    rcases (widths g).total (fold m y) (fold m x) with h|h|h
    · exact Or.inl (by simpa only [leftInv] using congrArg (unfoldAt m) h)
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)
  wf := InvImage.wf (fold m) (widths g).wf

def frontCode (g m : Nat) := Omega.along (bank g m) (foldCode m)
theorem frontExact (g m : Nat) : Represents (frontCode g m) (front g m) := by
  intro y x
  rw [frontCode,Omega.alongEval,Omega.foldExact,Omega.foldExact,written _ _ _ _ (inRange m x),
    characterized]
  rfl

theorem genuine {m x : Nat} (g : Nat) (e : (decode x).1 ≤ m) :
    check (widths g) x ≼ check (front g m) (unfoldAt m x) := by
  induction x using (widths g).wf.induction with
  | h x ih =>
    rw [checkEq (widths g),checkEq (front g m)]
    intro y
    refine ⟨unfoldAt m y,?_⟩
    dsimp only
    by_cases a : (widths g).lt y x
    · have b : (decode y).1 ≤ m :=
        Nat.le_trans (Or.elim a Nat.le_of_lt (fun t => Nat.le_of_eq t.1)) e
      have v : (front g m).lt (unfoldAt m y) (unfoldAt m x) := by
        change (widths g).lt (fold m (unfoldAt m y)) (fold m (unfoldAt m x))
        rw [rightInv b,rightInv e]; exact a
      rw [ite_eq_left a,ite_eq_left v]
      exact ih _ a b
    · rw [ite_eq_right a]; trivial

theorem frontStock (r m : Nat) :
    ∃ q : Pf, infer (Ctx.empty (r+3)) q =
      some ⟨[],[WO (Formula.formula (frontCode (r+1) m))]⟩ := by
  apply (Names.iffStock _ (by omega)).mpr
  intro M
  apply Names.Mixed.Numerics.Cut.pull (by omega)
  apply Names.Mixed.Numerics.WBank.safe
  intro j _
  exact (Names.iffStock _ (by omega)).mp
    (Names.Mixed.Numerics.Colours.Machine.each (r+3) (by omega) j) M

theorem lesser (r m : Nat) (full : Bool) :
    Earlier (descent (front (r+1) m)) (level (r+3) full) := by
  obtain ⟨q,h⟩ := frontStock r m
  let i : Target.Input (r+3) := ⟨_,q,h⟩
  intro rev
  exact properCap (k:=r+3) (by omega) (Target.budget i).2 full (Tree.trans rev
    (upper (by omega) i _ (frontExact _ _) true).2)

theorem finiteLater (r m : Nat) :
    ∃ d, m < d ∧ Earlier (descent (front (r+1) m))
      (descent (Graded.Code.historyOrder (r+1) d)) := by
  obtain ⟨d,h⟩ := covered (k:=r+3) true (lesser r m true)
  have b : Earlier (descent (front (r+1) m))
      (descent (Graded.Code.historyOrder (r+1) d)) :=
    fun v => (Graded.Code.historyStrict _ d).2 (Tree.trans v h)
  refine ⟨d,Nat.lt_of_not_ge ?_,b⟩
  intro e
  apply b
  refine Omega.descends (fun i => unfoldAt m (encode d i)) ?_
  intro y x t
  change (widths (r+1)).lt (fold m (unfoldAt m (encode d y))) (fold m (unfoldAt m (encode d x)))
  have inD (i) : (decode (encode d i)).1 ≤ m := by rw [decoded]; exact e
  rw [rightInv (inD _),rightInv (inD _)]
  exact (atIndex _ _ _ _ _).mpr (Or.inr ⟨rfl,t⟩)

theorem exactWidths (r : Nat) (full : Bool) :
    Same (descent (widths (r+1))) (level (r+3) full) := by
  constructor
  · intro x
    let m := (decode x).1
    obtain ⟨j,h⟩ := (lesser r m full).le (unfoldAt m x)
    exact ⟨j,Tree.trans (genuine (r+1) (m:=m) (x:=x) (Nat.le_refl _)) h⟩
  · apply (history (k:=r+3) (by omega) full _).mpr
    exact fun d => component (r+1) d

theorem notHere (r : Nat) (q : Pf) :
    infer (Ctx.empty (r+3)) q ≠ some ⟨[],[WO (Formula.formula (bare (r+1)))]⟩ := by
  intro h
  let i : Target.Input (r+3) := ⟨_,q,h⟩
  exact properCap (k:=r+3) (by omega) (Target.budget i).2 true
    (Tree.trans (exactWidths r true).2 (upper (by omega) i _ (characterized _) true).2)

theorem threshold (r n : Nat) :
    (∃ q : Pf, infer (Ctx.empty n) q =
      some ⟨[],[WO (Formula.formula (bare (r+1)))]⟩) ↔ r+4 ≤ n := by
  constructor
  · rintro ⟨q,h⟩
    exact Nat.le_of_not_gt fun low => notHere r q (Support.liftCheck h (by omega))
  · intro h
    have t : ∃ q : Pf, infer (Ctx.empty (r+4)) q =
        some ⟨[],[WO (Formula.formula (bare (r+1)))]⟩ := by
      apply (Names.iffStock _ (by omega)).mpr
      intro M
      apply Names.Mixed.Numerics.WBank.close
      exact Names.Mixed.Numerics.Cut.pull (by omega) ((Names.iffStock _ (by omega)).mp
        (Names.Mixed.Numerics.Telescope.jump r) M) _
    obtain ⟨q,w⟩ := t
    exact ⟨q,Support.liftCheck w h⟩

end Aperture.Levels.Widths

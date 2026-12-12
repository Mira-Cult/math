import ApertureWidthBank

/-! The fixed-grade stock calculation uses the very same occupied-tag
test, shift and tail graph. Only the finite list of actual callees
changes, so the proof stays at the original sort ceiling. -/
namespace Aperture.Names.Mixed.Numerics.WBank
open Z3Source Z3Source.Diagram Bridge Formula Levels.Widths
open Cut (keyVal Occupied seen moveTime allAt visible project)
noncomputable section
variable {B : Base} {m G g d : Nat}
open scoped Classical

theorem columnVal (g j : Nat) (y x : Q B) :
    two (column g j) y x = two (Graded.Code.program g j) (second y) (second x) := by
  unfold two column
  rw [evTwo,evOne,evOne,evProj,evProj]; rfl

theorem chooseColumn (g m : Nat) (a : Q B) :
    ∃ j, j ≤ m ∧ ∀ y x : Q B, first x = a →
      two (valve g m) y x = two (Graded.Code.program g j) (second y) (second x) := by
  induction m with
  | zero => exact ⟨0,Nat.le_refl _,fun y x _ => columnVal g 0 y x⟩
  | succ m ih =>
    have e (y x : Q B) (p : first x = a) : two (valve g (m+1)) y x =
        if a = numeral B (m+1) then two (column g (m+1)) y x else two (valve g m) y x := by
      rw [← p]
      unfold two
      rw [valve,eqIf,keyVal,evConst]; rfl
    by_cases h : a = numeral B (m+1)
    · refine ⟨m+1,Nat.le_refl _,fun y x p => ?_⟩
      rw [e y x p,ite_eq_left h,columnVal]
    · obtain ⟨j,u,t⟩ := ih
      refine ⟨j,Nat.le_succ_of_le u,fun y x p => ?_⟩
      rw [e y x p,ite_eq_right h,t _ _ p]

theorem peel {p : PR 2} {x y : Q B} (h : two (fork p) y x = S 0)
    (l : ¬first y < first x) :
    first y = first x ∧ two p y x = S 0 := by
  have e : two (fork p) y x = if first y < first x then S 0 else
      if first y = first x then two p y x else 0 := by
    unfold two fork
    rw [ltIf,eqIf,keyVal,keyVal,evInc,evZero]; rfl
  rw [e,ite_eq_right l] at h
  split at h
  · exact ⟨by assumption,h⟩
  · exact (S_ne_zero _ h.symm).elim

theorem minimum {M : Henkin (m+3)} {G : Nat} {p : PR 2}
    (c : Chain M (fork p) G) :
    ∃ (a : Q (Colours.model M)) (i x : NumTm), M.truth (record G i x) ∧
      first (Colours.val M x) = a ∧
      ∀ k y, M.truth (record G k y) → ¬first (Colours.val M y) < a := by
  obtain ⟨x,t⟩ := c.1.1 .zero
  obtain ⟨z,⟨y,⟨i,e⟩,b⟩,h⟩ := Height.least (seen M G)
    ⟨raw (first (Colours.val M x)),x,⟨.zero,t⟩,(lit_raw _).symm⟩
  refine ⟨Colours.val M z,i,y,e,b,?_⟩
  intro k v u w
  exact h (raw (first (Colours.val M v))) (Colours.val_lt.mpr (by
    rw [Colours.val_raw]; exact w)) ⟨v,⟨k,u⟩,(lit_raw _).symm⟩

theorem fixed (B : Base) {p : PR 2} (c : Chain B.table (fork p) G) (b t : NumTm)
    (w : B.table.truth (record G b t)) (a : Q B) (e : first (lit B t) = a)
    (l : ∀ k y, B.table.truth (record G k y) → ¬first (lit B y) < a) :
    ∀ i, allAt B G b a i := by
  apply Test.induct B.enough (visible B G b a)
  · intro x p
    have u := moveTime (B := B) (addZero _ B.enough b) p
    exact (congrArg first (lit_eq.mpr (c.1.2 b _ _ ⟨u,w⟩))).trans e
  · intro i ih y q
    have r := moveTime (B := B) (addNext _ B.enough b i) q
    obtain ⟨x,p⟩ := c.1.1 (.add b i)
    have v := (relation_iff B _ _ _).mp (c.2 _ _ _ p r)
    exact (peel v (by rw [ih x p]; exact l _ _ r)).1.trans (ih x p)

theorem selected (B : Base) (c : Chain B.table (bank g d) G)
    (b : NumTm) (a : Q B) (f : ∀ i, allAt B G b a i) :
    ∃ j, j ≤ d ∧ ∃ H, Chain B.table (Graded.Code.program g j) H := by
  obtain ⟨j,u,p⟩ := chooseColumn g d a
  obtain ⟨H,h,z⟩ := project B G b c.1
  refine ⟨j,u,H,h,?_⟩
  intro i x y e r
  obtain ⟨v,q,s⟩ := (z _ _).mp e
  obtain ⟨w,t,k⟩ := (z _ _).mp r
  have q₀ := (relation_iff B _ _ _).mp
    (c.2 _ _ _ q (moveTime (B := B) (addNext _ B.enough b i) t))
  have l : ¬first (lit B w) < first (lit B v) := by
    rw [f _ _ t,f _ _ q]
    exact not_lt (le_refl _)
  apply (relation_iff B _ _ _).mpr
  rw [← s,← k,← p _ _ (f _ _ q)]
  exact (peel (p := valve g d) q₀ l).2

theorem safe (M : Henkin (m+3)) (g d : Nat)
    (h : ∀ j, j ≤ d → Terminates M (Graded.Code.program g j)) :
    Terminates M (bank g d) := by
  apply Classical.byContradiction
  intro bad
  obtain ⟨G,c⟩ := chain.mp bad
  obtain ⟨a,b,t,w,e,l⟩ := minimum (p := valve g d) c
  obtain ⟨j,u,H,q⟩ := selected (Colours.model M) c b a
    (fixed (Colours.model M) (p := valve g d) c b t w a e l)
  exact chain.mpr ⟨H,q⟩ (h j u)
end
end Aperture.Names.Mixed.Numerics.WBank

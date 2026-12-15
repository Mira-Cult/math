import AperturePortBounds

/-! Any primitive-recursive row number, then the raw natural as
tie-breaker. No upper bound on row numbers is needed inside the model. -/
namespace Aperture.PositivePort.Rows
open Bridge Z3Source Z3Source.Diagram Names Names.Mixed Names.Mixed.Numerics
variable {k : Nat} {B : Base}

def code (r : PR 1) : PR 2 :=
  let y : PR 2 := .proj 0
  let x : PR 2 := .proj 1
  let a := Code.one r y
  let b := Code.one r x
  Code.ltIf a b yes (Code.eqIf a b (Code.ltIf y x yes .zero) .zero)

open scoped Classical in
theorem internal (r : PR 1) (y x : Numerics.Q B) :
    two (code r) y x =
      if one r y < one r x then S 0 else
        if one r y = one r x then (if y < x then S 0 else 0) else 0 := by
  simp only [two,code,Numerics.ltIf,Numerics.eqIf,evOne,Numerics.evProj,
    yes,evInc,Numerics.evZero]
  rfl

theorem less (r : PR 1) {y x : Numerics.Q B} (h : two (code r) y x = S 0) :
    one r y < one r x ∨ one r y = one r x ∧ y < x := by
  rw [internal] at h
  split at h
  · exact .inl (by assumption)
  · split at h
    · split at h
      · exact .inr ⟨by assumption,by assumption⟩
      · exact (S_ne_zero _ h.symm).elim
    · exact (S_ne_zero _ h.symm).elim

def Shelf (B : Base) (G : Nat) (r : PR 1) (z : Numerics.Q B) :=
  ∀ i x, B.table.truth (record G i x) → ¬ one r (lit B x) < z

def Rack (B : Base) (G : Nat) (r : PR 1) (u z : Numerics.Q B) :=
  ∀ i x, B.table.truth (record G i x) → one r (lit B x) = u → ¬ lit B x < z

theorem shelf (B : Base) (G : Nat) (r : PR 1) : Predicate B (Shelf B G r) := by
  refine Form.every (a := ext .nat base) (s := .nat) (F := fun i z => ∀ x,
    B.table.truth (record G i x) → ¬ one r (lit B x) < lit B z.1) B.low ?_
  refine Form.every (a := ext .nat (ext .nat base)) (s := .nat) (F := fun x z =>
    B.table.truth (record G z.1 x) → ¬ one r (lit B x) < lit B z.2.1) B.low ?_
  have h := ((Mixed.root.next .nat).next .nat).next .nat
  exact Form.arr (records B G h (.old (.fresh _ _)) (.fresh _ _))
    (seenLt (Term.one r (Term.here B _)) ((Term.here B _).old.old)).neg

theorem rack (B : Base) (G : Nat) (r : PR 1) (u : Numerics.Q B) : Predicate B (Rack B G r u) := by
  refine Form.every (a := ext .nat base) (s := .nat) (F := fun i z => ∀ x,
    B.table.truth (record G i x) → one r (lit B x) = u → ¬ lit B x < lit B z.1) B.low ?_
  refine Form.every (a := ext .nat (ext .nat base)) (s := .nat) (F := fun x z =>
    B.table.truth (record G z.1 x) → one r (lit B x) = u → ¬ lit B x < lit B z.2.1) B.low ?_
  have h := ((Mixed.root.next .nat).next .nat).next .nat
  exact Form.arr (records B G h (.old (.fresh _ _)) (.fresh _ _))
    (.arr (Numerics.same (Term.one r (Term.here B _)) (Term.fixed h u))
      (seenLt (Term.here B _) ((Term.here B _).old.old)).neg)

theorem terminates (B : Base) (r : PR 1) : Terminates B.table (code r) := by
  apply Classical.byContradiction
  intro n
  obtain ⟨G,c⟩ := chain.mp n
  have a : ∀ z, Shelf B G r z := by
    apply inductionQ (P := Shelf B G r) (shelf _ _ _)
    · exact fun _ _ _ => no_lt_zero _
    intro z pre
    have b : ∀ u, Rack B G r z u := by
      apply inductionQ (P := Rack B G r z) (rack _ _ _ _)
      · exact fun _ _ _ _ => no_lt_zero _
      intro u old i x hx eq l
      obtain ⟨y,hy⟩ := c.1.1 i.succ
      have e := less r ((read (B := B) _ _ _).mp (c.2 i x y hx hy))
      rw [eq] at e
      rcases e with low|⟨t,v⟩
      · exact pre _ _ hy low
      · exact old _ _ hy t (le_trans v (s_cancel l))
    intro i x hx e
    have t := s_cancel e
    have same : one r (lit B x) = z :=
      le_antisymm t ((dichotomy z _).resolve_right (pre i x hx))
    exact b (S (lit B x)) i x hx same (le_refl _)
  obtain ⟨x,h⟩ := c.1.1 .zero
  exact a (S (one r (lit B x))) .zero x h (le_refl _)

theorem checked (g : 2 ≤ k) (r : PR 1) : BinaryChecked k (code r) :=
  (iffStock _ g).mpr (fun M => terminates ⟨k,g,M⟩ r)

end Aperture.PositivePort.Rows

namespace Aperture.PositivePort.Rows
open Bridge Code Batch Descent
variable {k : Nat}

def Less (r : PR 1) (y x : Nat) :=
  unary r y < unary r x ∨ unary r y = unary r x ∧ y < x

theorem display (r : PR 1) (y x : Nat) :
    test (code r) y x =
      if unary r y < unary r x then 1 else
        if unary r y = unary r x then (if y < x then 1 else 0) else 0 := by
  simp only [test,code,runLt,runEq,runOne,evProj,evYes,evZero]
  rfl

theorem result (r : PR 1) (y x : Nat) :
    test (code r) y x = 1 ↔ Less r y x := by
  rw [display,Less]
  split
  next h => exact ⟨fun _ => .inl h,fun _ => rfl⟩
  next h =>
    rw [or_iff_right h]
    split
    next t => rw [and_iff_right t]; split <;> simp_all
    next t => simp [t]

theorem presentation (g : 2 ≤ k) (r : PR 1) :
    ∃ i : Levels.Present k, ∀ y x, (Levels.order i).lt y x ↔ Less r y x := by
  obtain ⟨d,h⟩ := checked g r
  have bits : ∀ y x, test (code r) y x = 0 ∨ test (code r) y x = 1 := by
    intro y x
    rw [display]
    repeat' first | split | exact Or.inl rfl | exact Or.inr rfl
  have irr : ∀ y, test (code r) y y ≠ 1 := by
    intro y; rw [Ne,result,Less];omega
  have trn : ∀ {y x z}, test (code r) y x = 1 → test (code r) x z = 1 →
      test (code r) y z = 1 := by
    intro y x z; rw [result,result,result,Less,Less,Less];omega
  have lin : ∀ y x, y=x ∨ test (code r) y x = 1 ∨ test (code r) x y = 1 := by
    intro y x; rw [result,result,Less,Less];omega
  exact ⟨⟨⟨_,d,h⟩,bits,irr,trn,lin⟩,result r⟩

end Aperture.PositivePort.Rows

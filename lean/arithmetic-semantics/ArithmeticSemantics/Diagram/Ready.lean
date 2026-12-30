import ArithmeticSemantics.Diagram.Henkin

/-! A compositional proof language for the one-table semantics. -/
namespace Z3Source.Diagram
open Ren

variable {k : Nat} {c : Ctx} {M : Henkin k} {x y : Fm} {s : SortTy} {u : Tm}
variable {P Q : Prop}

def Ready (k : Nat) (x : Fm) := ∃ c : Ctx, c.length = k ∧ x.wf c = true

def large (c : Ctx) (n : Nat) : Ctx := c.map (· + n)

theorem largeEq (a : c.allows s = true) (n : Nat) :
    (large c n).depth s = c.depth s + n := by
  have e : s.level < c.length := of_decide_eq_true a
  simp [large,Ctx.depth,List.getD_eq_getElem?_getD,List.getElem?_map,List.getElem?_eq_getElem e]

theorem larger (c : Ctx) (n : Nat) : Sound c (large c n) idMap := by
  refine ⟨by simp [large],?_⟩
  intro t g i e; rw [largeEq g]; unfold idMap; omega

def span : NumTm → Nat
  | .var i => i+1
  | .zero => 0
  | .succ x => span x
  | .add x y | .mul x y => max (span x) (span y)

theorem largeNum {x : NumTm} {n : Nat} (a : c.allows .nat = true) (h : span x ≤ n) :
    x.wf (large c n) = true := by
  have b := (ok (larger c n).1 _).symm.trans a
  induction x with
  | zero => exact b
  | var i => rw [span] at h; simp [NumTm.wf,b,largeEq a]; omega
  | succ _ t => exact t h
  | add _ _ l r | mul _ _ l r =>
    rw [span] at h
    simp only [NumTm.wf,Bool.and_eq_true]
    exact ⟨l (by omega),r (by omega)⟩

theorem largeTerm (a : c.allows s = true) (e : u.ty = s) :
    ∃ n, u.has (large c n) s = true := by
  subst s
  cases u with
  | num t => exact ⟨span t,(tm_has _ _ _).mpr ⟨largeNum a (Nat.le_refl _),rfl⟩⟩
  | setVar t i =>
    change c.allows (.set t) = true at a
    have b := (ok (larger c (i+1)).1 _).symm.trans a
    exact ⟨i+1,by simp [tm_has,Tm.ty,Tm.wf,b,largeEq a] <;> omega⟩

theorem opened (l : c.length = k) (a : c.allows s = true) (b : x.wf (c.push s) = true)
    (e : u.ty = s) : Ready k (x.subst s 0 u) := by
  obtain ⟨n,h⟩ := largeTerm a e
  have z := ((larger c n).upward s).fmOK b
  rw [id_up,id_fm] at z
  exact ⟨_,(larger c n).1.symm.trans l,
    sub_fm z ((ok (larger c n).1 _).symm.trans a) h (Nat.zero_le _)⟩

def Says (M : Henkin k) (x : Fm) (P : Prop) : Prop := Ready k x → (M.truth x ↔ P)

namespace Says
theorem same (x : Fm) : Says M x (M.truth x) := fun _ => Iff.rfl

theorem conj (p : Says M x P) (q : Says M y Q) : Says M (.and x y) (P ∧ Q) := by
  rintro ⟨c,l,w⟩
  simp only [Fm.wf,Bool.and_eq_true] at w
  rw [(M.laws l).conj w.1 w.2,p ⟨c,l,w.1⟩,q ⟨c,l,w.2⟩]

theorem arr (p : Says M x P) (q : Says M y Q) : Says M (.imp x y) (P → Q) := by
  rintro ⟨c,l,w⟩
  simp only [Fm.wf,Bool.and_eq_true] at w
  rw [(M.laws l).arr w.1 w.2,p ⟨c,l,w.1⟩,q ⟨c,l,w.2⟩]

theorem neg (p : Says M x P) : Says M (.neg x) (¬P) := by
  rintro ⟨c,l,w⟩
  rw [(M.laws l).neg (x := x) w,p ⟨c,l,w⟩]

theorem every {F : Tm → Prop} (p : ∀ u : Tm, u.ty = s → Says M (x.subst s 0 u) (F u)) :
    Says M (.all s x) (∀ u : Tm, u.ty = s → F u) := by
  rintro ⟨c,l,w⟩
  simp only [Fm.wf,Bool.and_eq_true] at w
  rw [M.forallLaw l w.1 w.2]
  exact ⟨fun a u e => (p u e (opened l w.1 w.2 e)).mp (a u e),
    fun a u e => (p u e (opened l w.1 w.2 e)).mpr (a u e)⟩

theorem everyN {F : NumTm → Prop} (p : ∀ u, Says M (x.subst .nat 0 (.num u)) (F u)) :
    Says M (.all .nat x) (∀ u : NumTm, F u) := by
  rintro ⟨c,l,w⟩
  simp only [Fm.wf,Bool.and_eq_true] at w
  rw [M.forallLaw l w.1 w.2]
  constructor
  · exact fun a u => (p u (opened l w.1 w.2 (u := .num u) rfl)).mp (a _ rfl)
  · intro a u e
    cases u with
    | num t => exact (p t (opened l w.1 w.2 e)).mpr (a t)
    | setVar => cases e

theorem someN {F : NumTm → Prop} (p : ∀ u, Says M (x.subst .nat 0 (.num u)) (F u)) :
    Says M (.ex .nat x) (∃ u : NumTm, F u) := by
  rintro ⟨c,l,w⟩
  simp only [Fm.wf,Bool.and_eq_true] at w
  rw [M.existsLaw l w.1 w.2]
  constructor
  · rintro ⟨u,e,a⟩
    cases u with
    | num t => exact ⟨t,(p t (opened l w.1 w.2 e)).mp a⟩
    | setVar => cases e
  · rintro ⟨u,g⟩
    exact ⟨.num u,rfl,(p u (opened l w.1 w.2 (u := .num u) rfl)).mpr g⟩

theorem everySet {F : Nat → Prop}
    (p : ∀ i, Says M (x.subst (.set s) 0 (.setVar s i)) (F i)) :
    Says M (.all (.set s) x) (∀ i : Nat, F i) := by
  rintro ⟨c,l,w⟩
  simp only [Fm.wf,Bool.and_eq_true] at w
  rw [M.forallLaw l w.1 w.2]
  constructor
  · exact fun a i => (p i (opened l w.1 w.2 (u := .setVar s i) rfl)).mp (a _ rfl)
  · intro a u e
    cases u with
    | num => cases e
    | setVar t i =>
      cases show t = s from SortTy.set.inj e
      exact (p i (opened l w.1 w.2 e)).mpr (a i)
end Says
end Z3Source.Diagram


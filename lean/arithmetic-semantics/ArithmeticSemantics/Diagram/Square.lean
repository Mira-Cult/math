import ArithmeticSemantics.Diagram.Rename

namespace Z3Source.Diagram.Ren
variable {s t : SortTy} {r q : Map} {u : Tm} {k : Nat}

def skip (k i : Nat) := if k ≤ i then i+1 else i

structure Square (s : SortTy) (k : Nat) (r q : Map) : Prop where
  here : q s k = k
  there : ∀ i, q s (skip k i) = skip k (r s i)
  other : ∀ t, s ≠ t → q t = r t

theorem square (s : SortTy) (r : Map) : Square s 0 r (up r s) := by
  constructor
  · simp [up,raised]
  · intro i; simp [up,skip,raised]
  · intro t e; simp [up,e]

theorem skip_inc (k i : Nat) : skip (k+1) (i+1) = skip k i + 1 := by
  unfold skip
  split <;> split <;> omega

theorem Square.next (h : Square s k r q) (t : SortTy) :
    Square s (under s t k) (up r t) (up q t) := by
  constructor
  · by_cases e : s = t
    · subst t; simp [up,under,raised,h.here]
    · simp [up,under,e,Ne.symm e,h.here]
  · intro i
    by_cases e : s = t
    · subst t
      simp only [under,up,ite_true]
      cases i with
      | zero => simp [skip,raised]
      | succ i => rw [skip_inc,raised,h.there,raised,skip_inc]
    · simp [under,up,e,Ne.symm e,h.there]
  · intro a e; simp [up,h.other a e]

theorem skip_surj (e : i ≠ k) : ∃ j, skip k j = i := by
  by_cases h : k ≤ i
  · exact ⟨i-1,by unfold skip; split <;> omega⟩
  · exact ⟨i,by simp [skip,h]⟩

theorem skip_num (k i : Nat) (w : NumTm) :
    NumTm.subst k w (.var (skip k i)) = .var i := by
  rw [NumTm.subst]
  simp only [skip]
  repeat' first | split | rfl | (congr 1 <;> omega)

theorem skip_tm (k i : Nat) (s : SortTy) (w : Tm) :
    Tm.subst (.set s) k w (.setVar s (skip k i)) = .setVar s i := by
  simp only [Tm.subst,ite_true,skip]
  repeat' first | split | rfl | (congr 1 <;> omega)

theorem num_sub (h : Square .nat k r q) (u x : NumTm) :
    num r (NumTm.subst k u x) = NumTm.subst k (num r u) (num q x) := by
  induction x with
  | var i =>
    by_cases e : i = k
    · subst i; simp only [num,NumTm.subst,h.here,ite_true]
    · obtain ⟨j,rfl⟩ := skip_surj e
      rw [skip_num,num,num,h.there,skip_num]
  | _ => simp_all [NumTm.subst,num]

theorem tm_sub (h : Square s k r q) (e : u.ty = s) (x : Tm) :
    tm r (Tm.subst s k u x) = Tm.subst s k (tm r u) (tm q x) := by
  subst s
  cases x with
  | num x =>
    cases u with
    | num y => exact congrArg Tm.num (num_sub h y x)
    | setVar a i =>
      have z : q .nat = r .nat := h.other _ (by simp [Tm.ty])
      change Tm.num (num r x) = Tm.num (num q x)
      induction x <;> simp_all [num]
  | setVar a i =>
    by_cases g : u.ty = .set a
    · rw [g] at h ⊢
      by_cases e : i = k
      · subst i; simp only [tm,Tm.subst,h.here,ite_true]
      · obtain ⟨j,rfl⟩ := skip_surj e
        rw [skip_tm,tm,tm,h.there,skip_tm]
    · simp only [tm,Tm.subst,g,ite_false,h.other _ g]

theorem fm_sub (h : Square s k r q) (e : u.ty = s) (x : Fm) :
    fm r (x.subst s k u) = (fm q x).subst s k (tm r u) := by
  induction x generalizing k r q u with
  | eq | mem => simp [Fm.subst,fm,tm_sub h e]
  | ex a x i | all a x i =>
    simp only [Fm.subst,fm]
    rw [i (h.next a) ((lift_ty a 0 u).trans e),tm_lift]
  | neg _ p => exact congrArg Fm.neg (p h e)
  | and _ _ p z | imp _ _ p z | or _ _ p z => simp only [Fm.subst,fm,p h e,z h e]
  | bot => rfl

theorem subst0 (r : Map) (e : u.ty = s) (x : Fm) :
    fm r (x.subst s 0 u) = (fm (up r s) x).subst s 0 (tm r u) :=
  fm_sub (square s r) e x

end Z3Source.Diagram.Ren


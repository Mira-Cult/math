import Std

import ArithmeticCalculus.Embedding

/-! Scope arithmetic for the stock per-sort de Bruijn operations. -/
namespace Z3Source.Diagram

variable {c : Ctx} {s t : SortTy} {a : Fm} {i k : Nat} {u v : Tm}

theorem inc_comm (c : Ctx) (i j : Nat) : incAt i (incAt j c) = incAt j (incAt i c) := by
  induction c generalizing i j with
  | nil => simp [incAt]
  | cons n c ih => cases i <;> cases j <;> simp [incAt,ih]

theorem comm (c : Ctx) (s t : SortTy) : (c.push s).push t = (c.push t).push s :=
  inc_comm _ _ _

theorem depth_inc (c : Ctx) (i j : Nat) (e : j < c.length) :
    (incAt i c).getD j 0 = if j = i then c.getD j 0 + 1 else c.getD j 0 := by
  induction c generalizing i j with
  | nil => simp at e
  | cons n c ih =>
    cases i <;> cases j <;> simp_all [incAt,List.getD_eq_getElem?_getD]

theorem depth (h : c.allows s = true) (t : SortTy) :
    (c.push t).depth s = under s t (c.depth s) := by
  have eq : s.level = t.level ↔ s = t := ⟨SortTy.level_injective,by rintro rfl; rfl⟩
  unfold Ctx.depth Ctx.push under
  rw [depth_inc _ _ _ (of_decide_eq_true h)]
  simp only [eq]

theorem bound (h : c.allows s = true) (e : k ≤ c.depth s) (t : SortTy) :
    under s t k ≤ (c.push t).depth s := by
  rw [depth h]
  unfold under
  split <;> omega

theorem lift_num (x : NumTm) (t : SortTy) (k : Nat) (h : x.wf c = true) :
    (if t = .nat then x.lift k else x).wf (c.push t) = true := by
  induction x with
  | var i =>
    simp only [NumTm.wf,Bool.and_eq_true,decide_eq_true_eq] at h
    rw [NumTm.lift]
    split <;> try split
    all_goals simp only [NumTm.wf,Ctx.allows_push,depth h.1,under,h.1,Bool.true_and,
      decide_eq_true_eq]
    all_goals grind
  | zero => simpa [NumTm.lift,NumTm.wf,Ctx.allows_push] using h
  | succ x ih =>
    simpa [NumTm.lift,NumTm.wf,apply_ite] using ih h
  | add x y f g | mul x y f g =>
    simp only [NumTm.wf,Bool.and_eq_true] at h
    by_cases e : t = .nat <;>
      simp [e,NumTm.lift,NumTm.wf] at * <;> exact ⟨f h.1,g h.2⟩

theorem lift_tm (e : u.has c s = true) (t : SortTy) (k : Nat) :
    (u.lift t k).has (c.push t) s = true := by
  cases u with
  | num x =>
    simp only [Tm.has,Bool.and_eq_true,Tm.wf,Tm.ty] at e
    have n := lift_num x t k e.1
    cases t <;> simp [Tm.has,Tm.lift,Tm.wf,Tm.ty] at n ⊢ <;> exact ⟨n,e.2⟩
  | setVar a i =>
    simp only [Tm.has,Tm.wf,Tm.ty,Bool.and_eq_true,decide_eq_true_eq] at e
    simp only [Tm.lift]
    split <;> simp only [Tm.has,Tm.wf,Tm.ty,Bool.and_eq_true,decide_eq_true_eq,
      Ctx.allows_push,e.1.1,depth e.1.1,under] <;> grind

theorem lift_fm (h : a.wf c = true) (s : SortTy) (k : Nat) :
    (a.lift s k).wf (c.push s) = true := by
  induction a generalizing c k with
  | bot => rfl
  | eq | mem =>
    simp only [Fm.lift,Fm.wf,Bool.and_eq_true,Ctx.allows_push] at *
    exact ⟨⟨h.1.1,lift_tm h.1.2 _ _⟩,lift_tm h.2 _ _⟩
  | neg _ g => exact g h _
  | and _ _ p q | imp _ _ p q | or _ _ p q =>
    simp only [Fm.lift,Fm.wf,Bool.and_eq_true] at *
    exact ⟨p h.1 _,q h.2 _⟩
  | all t a g | ex t a g =>
    simp only [Fm.lift,Fm.wf,Bool.and_eq_true,Ctx.allows_push] at *
    rw [comm c s t]
    exact ⟨h.1,g h.2 _⟩


theorem sub_num {x w : NumTm} (e : w.wf c = true)
    (h : x.wf (c.push .nat) = true) (m : k ≤ c.depth .nat) :
    (NumTm.subst k w x).wf c = true := by
  induction x with
  | var i =>
    simp only [NumTm.wf,Ctx.allows_push,Bool.and_eq_true,decide_eq_true_eq] at h
    rw [depth h.1] at h
    simp only [under,ite_true] at h
    rw [NumTm.subst]
    split
    · exact e
    split <;> simp only [NumTm.wf,h.1,Bool.true_and,decide_eq_true_eq] <;> omega
  | zero => simpa [NumTm.wf,NumTm.subst,Ctx.allows_push] using h
  | succ x ih => exact ih h
  | add x y p q | mul x y p q =>
    simp only [NumTm.wf,NumTm.subst,Bool.and_eq_true] at *
    exact ⟨p h.1,q h.2⟩

theorem same_num {x : NumTm} (e : t ≠ .nat) (h : x.wf (c.push t) = true) :
    x.wf c = true := by
  induction x with
  | var i =>
    simp only [NumTm.wf,Ctx.allows_push,Bool.and_eq_true,decide_eq_true_eq] at *
    rwa [depth h.1,under,ite_eq_right (Ne.symm e)] at h
  | zero => simpa [NumTm.wf,Ctx.allows_push] using h
  | succ x ih => exact ih h
  | add x y p q | mul x y p q =>
    simp only [NumTm.wf,Bool.and_eq_true] at *
    exact ⟨p h.1,q h.2⟩

theorem tm_has (x : Tm) (c : Ctx) (s : SortTy) :
    x.has c s = true ↔ x.wf c = true ∧ x.ty = s := by
  rw [Tm.has,Bool.and_eq_true]
  exact and_congr_right fun _ => ⟨of_decide_eq_true,decide_eq_true⟩

theorem sub_tm (h : u.has (c.push s) t = true) (e : v.has c s = true)
    (m : k ≤ c.depth s) : (Tm.subst s k v u).has c t = true := by
  rw [tm_has] at e h ⊢
  rcases h with ⟨h,rfl⟩
  rcases e with ⟨e,rfl⟩
  cases u with
  | num x =>
    cases v with
    | num w => exact ⟨sub_num e h m,rfl⟩
    | setVar a i => exact ⟨same_num (t := .set a) (by simp) h,rfl⟩
  | setVar a i =>
    simp only [Tm.wf,Ctx.allows_push,Bool.and_eq_true,decide_eq_true_eq] at h
    rw [depth h.1] at h
    simp only [Tm.subst,under] at *
    by_cases z : v.ty = .set a
    · simp only [z,ite_true] at m h ⊢
      split
      · exact ⟨e,z⟩
      split <;> refine ⟨?_,rfl⟩ <;> simp [Tm.wf,h.1] <;> omega
    · simp only [Ne.symm z,ite_false] at h
      rw [ite_eq_right z]; exact ⟨by simp [Tm.wf,h.1,h.2],rfl⟩

theorem sub_fm (h : a.wf (c.push s) = true) (g : c.allows s = true)
    (e : v.has c s = true) (m : k ≤ c.depth s) : (a.subst s k v).wf c = true := by
  induction a generalizing c k v with
  | bot => rfl
  | eq | mem =>
    simp only [Fm.subst,Fm.wf,Bool.and_eq_true,Ctx.allows_push] at *
    exact ⟨⟨h.1.1,sub_tm h.1.2 e m⟩, sub_tm h.2 e m⟩
  | neg _ p => exact p h g e m
  | and _ _ p q | imp _ _ p q | or _ _ p q =>
    simp only [Fm.subst,Fm.wf,Bool.and_eq_true] at *
    exact ⟨p h.1 g e m,q h.2 g e m⟩
  | all t a p | ex t a p =>
    simp only [Fm.subst,Fm.wf,Bool.and_eq_true,Ctx.allows_push] at h ⊢
    rw [comm c s t] at h
    exact ⟨h.1,p h.2 (by rwa [Ctx.allows_push]) (lift_tm e _ _) (bound g m _)⟩

end Z3Source.Diagram


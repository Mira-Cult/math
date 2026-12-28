import ArithmeticCalculus.Derivation

/-! Scope of every accepted stock sequent. Syntax lemmas adapted from
   the internal-proof lane, independent of its semantic construction. -/
namespace Z3Source.OpenWf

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
    cases i <;> cases j
    · rfl
    · rw [ite_eq_right (by omega)]; rfl
    · rw [ite_eq_right (by omega)]; rfl
    · simp only [incAt,List.getD_eq_getElem?_getD,List.getElem?_cons_succ,Nat.succ.injEq]
      exact ih _ _ (Nat.lt_of_succ_lt_succ e)

-- Keep the syntactic transport independent of classical choice.
theorem levelInj {s t : SortTy} (e : s.level = t.level) : s = t := by
  induction s generalizing t with
  | nat => cases t <;> first | rfl | contradiction
  | set s ih =>
    cases t with
    | nat => contradiction
    | set t => exact congrArg SortTy.set (ih (Nat.succ.inj e))

theorem depth (h : c.allows s = true) (t : SortTy) :
    (c.push t).depth s = under s t (c.depth s) := by
  have eq : s.level = t.level ↔ s = t := ⟨levelInj,by rintro rfl; rfl⟩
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
    cases t <;> by_cases p : k ≤ i <;>
      simp [NumTm.lift,NumTm.wf,Ctx.allows_push,depth h.1,under,h.1,p] <;> omega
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
    have eq := of_decide_eq_true e.2
    subst s
    by_cases ht : t = .set a
    · subst t
      by_cases p : k ≤ i <;>
        simp [Tm.lift,Tm.has,Tm.ty,Tm.wf,Ctx.allows_push,e.1.1,depth e.1.1,under,p] <;> omega
    · simp [Tm.lift,Tm.has,Tm.ty,ht,Tm.wf,Ctx.allows_push,e.1.1,depth e.1.1,under,Ne.symm ht,e.1.2]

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

variable {x : Fm}

theorem below (h : c.allows (.set s) = true) : c.allows s = true := by
  have e : s.level+1 < c.length := of_decide_eq_true h
  exact decide_eq_true (Nat.lt_trans (Nat.lt_succ_self _) e : s.level < c.length)

theorem vn (h : c.allows s = true) : (Tm.var0 s).has (c.push s) s = true := by
  cases s <;> simp [tm_has,Tm.var0,Tm.wf,Tm.ty,NumTm.wf,Ctx.allows_push,h,depth h,under]

theorem setHere (h : c.allows (.set s) = true) :
    (Tm.setVar s 0).has (c.push (.set s)) (.set s) = true := vn h

theorem specFits (h : c.allows (.set s) = true) (b : x.wf (c.push s) = true) :
    (specFormula s x).wf (c.push (.set s)) = true := by
  have f := lift_fm b (.set s) 0
  rw [comm] at f
  have hm : (Fm.mem s (Tm.var0 s) (.setVar s 0)).wf ((c.push (.set s)).push s) = true := by
    have w := lift_tm (setHere h) s 1
    rw [Tm.lift,ite_eq_right (by omega : ¬(s = .set s ∧ 1 ≤ 0))] at w
    have u := vn (s := s) (c := c.push (.set s)) (by rw [Ctx.allows_push]; exact below h)
    simp only [Fm.wf,Bool.and_eq_true,Ctx.allows_push]
    exact ⟨⟨h,u⟩,w⟩
  simp only [specFormula,Fm.iff,Fm.wf,Bool.and_eq_true,Ctx.allows_push] at hm ⊢
  exact ⟨below h,⟨hm,f⟩,⟨f,hm⟩⟩

theorem extFits (h : c.allows (.set s) = true) : (extFormula s).wf c = true := by
  have x := below h
  have hs : s ≠ .set s := by
    intro e
    exact Nat.ne_of_lt (Nat.lt_succ_self s.level) (congrArg SortTy.level e)
  have me := vn (c := (c.push (.set s)).push (.set s)) (s := s)
    (by simpa only [Ctx.allows_push] using x)
  simp only [extFormula,Fm.iff,Fm.wf,Bool.and_eq_true,Ctx.allows_push,me]
  simp [tm_has,Tm.ty,Tm.wf,Ctx.allows_push,depth,under,h,x,Ne.symm hs] <;> omega

theorem indFits (h : c.allows .nat = true) (b : x.wf (c.push .nat) = true) :
    (indFormula x).wf c = true := by
  have z : (Tm.num .zero).has c .nat = true := by simp [Tm.has,Tm.wf,Tm.ty,NumTm.wf,h]
  have n : (Tm.num (.succ (.var 0))).has (c.push .nat) .nat = true := vn h
  have h1 := sub_fm b h z (Nat.zero_le _)
  have h2 := sub_fm (lift_fm b .nat 1) (by rwa [Ctx.allows_push]) n (Nat.zero_le _)
  simp only [indFormula,Fm.wf,Fm.substSucc,Bool.and_eq_true]
  exact ⟨h1,⟨h,b,h2⟩,h,b⟩

theorem paFits (h : c.allows .nat = true) (a : PAAxiom) : a.formula.wf c = true := by
  cases a <;>
    simp [PAAxiom.formula,Fm.wf,Fm.eqN,tm_has,Tm.ty,Tm.wf,NumTm.wf,Ctx.allows_push,
      h,depth,under] <;> omega

theorem insertOK {a : Fm} {r : Nat} {xs ys : List Fm} (e : insertAt? r a xs = some ys)
    (h : (a::xs).all (Fm.wf c) = true) : ys.all (Fm.wf c) = true := by
  induction r generalizing xs ys with
  | zero => simp only [insertAt?,Option.some.injEq] at e; exact e ▸ h
  | succ j ih =>
    cases xs with
    | nil => cases e
    | cons b xs =>
      cases g : insertAt? j a xs with
      | none => simp [insertAt?,g] at e
      | some zs =>
        simp only [insertAt?,g,Option.map_some,Option.some.injEq] at e
        subst ys
        simp only [List.all_cons,Bool.and_eq_true] at h ⊢
        exact ⟨h.2.1,ih g (by simp only [List.all_cons,Bool.and_eq_true]; exact ⟨h.1,h.2.2⟩)⟩

theorem inputs (o : Option Seq) : o = none ∨ ∃ xs ys, o = some ⟨xs,ys⟩ := by
  cases o with
  | none => exact .inl rfl
  | some q => exact .inr ⟨_,_,rfl⟩

theorem needed {p : Prop} [Decidable p] {x : Option Seq} {y : Seq} :
    ((if p then x else none) = some y) ↔ (p ∧ x = some y) := by
  by_cases h : p <;> simp [h]

set_option maxHeartbeats 1500000 in
theorem checked {p : Pf} {q : Seq} (e : infer c p = some q) : q.wf c = true := by
  induction p generalizing c q with
  | id a =>
    simp only [infer,needed,Option.some.injEq] at e
    obtain ⟨g,rfl⟩ := e
    simp [Seq.wf,g]
  | botL =>
    simp only [infer,Option.some.injEq] at e
    subst q
    exact rfl
  | wkL a p i =>
    rcases inputs (infer c p) with h|⟨xs,ys,h⟩
    · simp [infer,h] at e
    simp only [infer,h,needed,Option.some.injEq] at e
    obtain ⟨g,rfl⟩ := e
    have B := i h
    simp only [Seq.wf,List.all_cons,Bool.and_eq_true] at B ⊢
    exact ⟨⟨g,B.1⟩,B.2⟩
  | wkR a p i =>
    rcases inputs (infer c p) with h|⟨xs,ys,h⟩
    · simp [infer,h] at e
    simp only [infer,h,needed,Option.some.injEq] at e
    obtain ⟨g,rfl⟩ := e
    have B := i h
    simp only [Seq.wf,List.all_cons,Bool.and_eq_true] at B ⊢
    exact ⟨B.1,g,B.2⟩
  | ctrL p i =>
    rcases inputs (infer c p) with h|⟨xs,ys,h⟩
    · simp [infer,h] at e
    rcases xs with _|⟨a,xs⟩
    · simp [infer,h] at e
    rcases xs with _|⟨b,xs⟩
    · simp [infer,h] at e
    simp only [infer,h,needed,Option.some.injEq] at e
    obtain ⟨g,rfl⟩ := e
    subst b
    have B := i h
    simp only [Seq.wf,List.all_cons,Bool.and_eq_true] at B ⊢
    exact ⟨B.1.2,B.2⟩
  | ctrR p i =>
    rcases inputs (infer c p) with h|⟨xs,ys,h⟩
    · simp [infer,h] at e
    rcases ys with _|⟨a,ys⟩
    · simp [infer,h] at e
    rcases ys with _|⟨b,ys⟩
    · simp [infer,h] at e
    simp only [infer,h,needed,Option.some.injEq] at e
    obtain ⟨g,rfl⟩ := e
    subst b
    have B := i h
    simp only [Seq.wf,List.all_cons,Bool.and_eq_true] at B ⊢
    exact ⟨B.1,B.2.2⟩
  | unfocusL r p i =>
    rcases inputs (infer c p) with h|⟨xs,ys,h⟩
    · simp [infer,h] at e
    rcases xs with _|⟨a,xs⟩
    · simp [infer,h] at e
    simp only [infer,h] at e
    obtain ⟨w,f,rfl⟩ := Option.map_eq_some_iff.mp e
    have B := i h
    simp only [Seq.wf,List.all_cons,Bool.and_eq_true] at B ⊢
    exact ⟨insertOK f (by simp only [List.all_cons,Bool.and_eq_true]; exact B.1),B.2⟩
  | unfocusR r p i =>
    rcases inputs (infer c p) with h|⟨xs,ys,h⟩
    · simp [infer,h] at e
    rcases ys with _|⟨a,ys⟩
    · simp [infer,h] at e
    simp only [infer,h] at e
    obtain ⟨w,f,rfl⟩ := Option.map_eq_some_iff.mp e
    have B := i h
    simp only [Seq.wf,List.all_cons,Bool.and_eq_true] at B ⊢
    exact ⟨B.1,insertOK f (by simp only [List.all_cons,Bool.and_eq_true]; exact B.2)⟩
  | cut u p l i j =>
    rcases inputs (infer c p) with h|⟨xs,ys,h⟩
    · simp [infer,h] at e
    rcases inputs (infer c l) with h2|⟨xs2,ys2,h2⟩
    · simp [infer,h2] at e
    rcases ys with _|⟨a,ys⟩
    · simp [infer,h,h2] at e
    rcases xs2 with _|⟨b,xs2⟩
    · simp [infer,h,h2] at e
    simp only [infer,h,h2,needed,Bool.and_eq_true,decide_eq_true_eq,Option.some.injEq] at e
    obtain ⟨wf,g,rfl⟩ := e
    obtain ⟨⟨⟨ga,gb⟩,gu⟩,gv⟩ := g
    subst a b xs ys
    have B := i h
    simp only [Seq.wf,List.all_cons,Bool.and_eq_true] at B ⊢
    exact ⟨B.1,B.2.2⟩
  | negL p i =>
    rcases inputs (infer c p) with h|⟨xs,ys,h⟩
    · simp [infer,h] at e
    rcases ys with _|⟨a,ys⟩
    · simp [infer,h] at e
    simp only [infer,h,Option.some.injEq] at e
    subst q
    have B := i h
    simp only [Seq.wf,List.all_cons,Bool.and_eq_true,Fm.wf] at B ⊢
    exact ⟨⟨B.2.1,B.1⟩,B.2.2⟩
  | negR p i =>
    rcases inputs (infer c p) with h|⟨xs,ys,h⟩
    · simp [infer,h] at e
    rcases xs with _|⟨a,xs⟩
    · simp [infer,h] at e
    simp only [infer,h,Option.some.injEq] at e
    subst q
    have B := i h
    simp only [Seq.wf,List.all_cons,Bool.and_eq_true,Fm.wf] at B ⊢
    exact ⟨B.1.2,B.1.1,B.2⟩
  | impL p l i j =>
    rcases inputs (infer c p) with h|⟨xs,ys,h⟩
    · simp [infer,h] at e
    rcases inputs (infer c l) with h2|⟨xs2,ys2,h2⟩
    · simp [infer,h2] at e
    rcases ys with _|⟨a,ys⟩
    · simp [infer,h,h2] at e
    rcases xs2 with _|⟨b,xs2⟩
    · simp [infer,h,h2] at e
    simp only [infer,h,h2,needed,Bool.and_eq_true,decide_eq_true_eq,Option.some.injEq] at e
    obtain ⟨g,rfl⟩ := e
    obtain ⟨gx,gy⟩ := g
    subst xs ys
    have B := i h
    have D := j h2
    simp only [Seq.wf,List.all_cons,Bool.and_eq_true,Fm.wf] at B D ⊢
    exact ⟨⟨⟨B.2.1,D.1.1⟩,B.1⟩,B.2.2⟩
  | impR p i =>
    rcases inputs (infer c p) with h|⟨xs,ys,h⟩
    · simp [infer,h] at e
    rcases xs with _|⟨a,xs⟩
    · simp [infer,h] at e
    rcases ys with _|⟨b,ys⟩
    · simp [infer,h] at e
    simp only [infer,h,Option.some.injEq] at e
    subst q
    have B := i h
    simp only [Seq.wf,List.all_cons,Bool.and_eq_true,Fm.wf] at B ⊢
    exact ⟨B.1.2,⟨B.1.1,B.2.1⟩,B.2.2⟩
  | andL1 b p i =>
    rcases inputs (infer c p) with h|⟨xs,ys,h⟩
    · simp [infer,h] at e
    rcases xs with _|⟨a,xs⟩
    · simp [infer,h] at e
    simp only [infer,h,needed,Option.some.injEq] at e
    obtain ⟨g,rfl⟩ := e
    have B := i h
    simp only [Seq.wf,List.all_cons,Bool.and_eq_true,Fm.wf] at B ⊢
    exact ⟨⟨⟨B.1.1,g⟩,B.1.2⟩,B.2⟩
  | andL2 a p i =>
    rcases inputs (infer c p) with h|⟨xs,ys,h⟩
    · simp [infer,h] at e
    rcases xs with _|⟨b,xs⟩
    · simp [infer,h] at e
    simp only [infer,h,needed,Option.some.injEq] at e
    obtain ⟨g,rfl⟩ := e
    have B := i h
    simp only [Seq.wf,List.all_cons,Bool.and_eq_true,Fm.wf] at B ⊢
    exact ⟨⟨⟨g,B.1.1⟩,B.1.2⟩,B.2⟩
  | andR p l i j =>
    rcases inputs (infer c p) with h|⟨xs,ys,h⟩
    · simp [infer,h] at e
    rcases inputs (infer c l) with h2|⟨xs2,ys2,h2⟩
    · simp [infer,h2] at e
    rcases ys with _|⟨a,ys⟩
    · simp [infer,h,h2] at e
    rcases ys2 with _|⟨b,ys2⟩
    · simp [infer,h,h2] at e
    simp only [infer,h,h2,needed,Bool.and_eq_true,decide_eq_true_eq,Option.some.injEq] at e
    obtain ⟨g,rfl⟩ := e
    obtain ⟨gx,gy⟩ := g
    subst xs2 ys2
    have B := i h
    have D := j h2
    simp only [Seq.wf,List.all_cons,Bool.and_eq_true,Fm.wf] at B D ⊢
    exact ⟨B.1,⟨B.2.1,D.2.1⟩,B.2.2⟩
  | orL p l i j =>
    rcases inputs (infer c p) with h|⟨xs,ys,h⟩
    · simp [infer,h] at e
    rcases inputs (infer c l) with h2|⟨xs2,ys2,h2⟩
    · simp [infer,h2] at e
    rcases xs with _|⟨a,xs⟩
    · simp [infer,h,h2] at e
    rcases xs2 with _|⟨b,xs2⟩
    · simp [infer,h,h2] at e
    simp only [infer,h,h2,needed,Bool.and_eq_true,decide_eq_true_eq,Option.some.injEq] at e
    obtain ⟨g,rfl⟩ := e
    obtain ⟨gx,gy⟩ := g
    subst xs2 ys2
    have B := i h
    have D := j h2
    simp only [Seq.wf,List.all_cons,Bool.and_eq_true,Fm.wf] at B D ⊢
    exact ⟨⟨⟨B.1.1,D.1.1⟩,B.1.2⟩,B.2⟩
  | orR1 b p i =>
    rcases inputs (infer c p) with h|⟨xs,ys,h⟩
    · simp [infer,h] at e
    rcases ys with _|⟨a,ys⟩
    · simp [infer,h] at e
    simp only [infer,h,needed,Option.some.injEq] at e
    obtain ⟨g,rfl⟩ := e
    have B := i h
    simp only [Seq.wf,List.all_cons,Bool.and_eq_true,Fm.wf] at B ⊢
    exact ⟨B.1,⟨B.2.1,g⟩,B.2.2⟩
  | orR2 a p i =>
    rcases inputs (infer c p) with h|⟨xs,ys,h⟩
    · simp [infer,h] at e
    rcases ys with _|⟨b,ys⟩
    · simp [infer,h] at e
    simp only [infer,h,needed,Option.some.injEq] at e
    obtain ⟨g,rfl⟩ := e
    have B := i h
    simp only [Seq.wf,List.all_cons,Bool.and_eq_true,Fm.wf] at B ⊢
    exact ⟨B.1,⟨g,B.2.1⟩,B.2.2⟩
  | allL s z u p i =>
    rcases inputs (infer c p) with h|⟨xs,ys,h⟩
    · simp [infer,h] at e
    rcases xs with _|⟨a,xs⟩
    · simp [infer,h] at e
    simp only [infer,h,needed,Bool.and_eq_true,Option.some.injEq] at e
    obtain ⟨g,ga,rfl⟩ := e
    subst a
    have B := i h
    simp only [Seq.wf,List.all_cons,Bool.and_eq_true,Fm.wf] at B ⊢
    exact ⟨⟨g.1,B.1.2⟩,B.2⟩
  | exR s z u p i =>
    rcases inputs (infer c p) with h|⟨xs,ys,h⟩
    · simp [infer,h] at e
    rcases ys with _|⟨a,ys⟩
    · simp [infer,h] at e
    simp only [infer,h,needed,Bool.and_eq_true,Option.some.injEq] at e
    obtain ⟨g,ga,rfl⟩ := e
    subst a
    have B := i h
    simp only [Seq.wf,List.all_cons,Bool.and_eq_true,Fm.wf] at B ⊢
    exact ⟨B.1,g.1,B.2.2⟩
  | allR s z l p i =>
    rcases inputs (infer (c.push s) p) with h|⟨xs,ys,h⟩
    · simp [infer,h] at e
    simp only [infer,h,needed,Bool.and_eq_true,Option.some.injEq] at e
    obtain ⟨g,ge,rfl⟩ := e
    simp only [Seq.wf,List.all_cons,Bool.and_eq_true,Fm.wf] at g ⊢
    exact ⟨g.2.1,g.1,g.2.2⟩
  | exL s z l p i =>
    rcases inputs (infer (c.push s) p) with h|⟨xs,ys,h⟩
    · simp [infer,h] at e
    simp only [infer,h,needed,Bool.and_eq_true,Option.some.injEq] at e
    obtain ⟨g,ge,rfl⟩ := e
    simp only [Seq.wf,List.all_cons,Bool.and_eq_true,Fm.wf] at g ⊢
    exact ⟨⟨g.1,g.2.1⟩,g.2.2⟩
  | comp s x =>
    simp only [infer,needed,Bool.and_eq_true,Option.some.injEq] at e
    obtain ⟨g,rfl⟩ := e
    simp only [Seq.wf,List.all_cons,List.all_nil,compFormula,Fm.wf,Bool.and_eq_true]
    exact ⟨trivial,⟨g.1,specFits g.1 g.2⟩,trivial⟩
  | ext s =>
    simp only [infer,needed,Option.some.injEq] at e
    obtain ⟨g,rfl⟩ := e
    simp [Seq.wf,extFits g]
  | ind x =>
    simp only [infer,needed,Bool.and_eq_true,Option.some.injEq] at e
    obtain ⟨g,rfl⟩ := e
    simp [Seq.wf,indFits g.1 g.2]
  | eqRefl s u =>
    simp only [infer,needed,Bool.and_eq_true,Option.some.injEq] at e
    obtain ⟨g,rfl⟩ := e
    simp [Seq.wf,Fm.wf,g.1,g.2]
  | eqSubst s u w z =>
    simp only [infer,needed,Bool.and_eq_true,Option.some.injEq] at e
    obtain ⟨g,rfl⟩ := e
    simp [Seq.wf,Fm.wf,g.1.1.1,g.1.1.2,g.1.2,
      sub_fm g.2 g.1.1.1 g.1.1.2 (Nat.zero_le _),sub_fm g.2 g.1.1.1 g.1.2 (Nat.zero_le _)]
  | pa a =>
    simp only [infer,needed,Option.some.injEq] at e
    obtain ⟨g,rfl⟩ := e
    simp [Seq.wf,paFits g]

theorem subst (h : a.wf (c.push s) = true) (g : c.allows s = true)
    (e : v.has c s = true) : (a.subst s 0 v).wf c = true :=
  sub_fm h g e (Nat.zero_le _)

theorem lift (h : a.wf c = true) (s : SortTy) : (a.lift s 0).wf (c.push s) = true :=
  lift_fm h s 0

end Z3Source.OpenWf

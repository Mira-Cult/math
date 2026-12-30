import ArithmeticSemantics.Diagram.Rename

/-! Scope-preserving and extensionally equal renamings. -/
namespace Z3Source.Diagram.Ren
variable {c d : Ctx} {s t : SortTy} {x : Fm} {r q : Map} {u : Tm}

def Sound (c d : Ctx) (r : Map) :=
  c.length = d.length ∧ ∀ t, c.allows t = true → ∀ i, i < c.depth t → r t i < d.depth t

def Same (c : Ctx) (r q : Map) :=
  ∀ t, c.allows t = true → ∀ i, i < c.depth t → r t i = q t i

def idMap : Map := fun _ i => i

theorem ok (e : c.length = d.length) (s : SortTy) : c.allows s = d.allows s := by
  simp [Ctx.allows,e]

theorem Sound.upward (h : Sound c d r) (s : SortTy) :
    Sound (c.push s) (d.push s) (up r s) := by
  refine ⟨by simp [Ctx.push_length,h.1],?_⟩
  intro t g i e
  rw [Ctx.allows_push] at g
  rw [depth g] at e
  rw [depth (show d.allows t = true by rwa [←ok h.1])]
  by_cases eq : s = t
  · subst s
    cases i <;> simp [up,raised,under] at e ⊢
    exact h.2 _ g _ e
  · simp [up,under,eq,Ne.symm eq] at e ⊢
    exact h.2 _ g _ e

theorem Same.upward (h : Same c r q) (s : SortTy) :
    Same (c.push s) (up r s) (up q s) := by
  intro t g i e
  rw [Ctx.allows_push] at g
  rw [depth g] at e
  by_cases eq : s = t
  · subst s
    cases i <;> simp [up,raised,under] at e ⊢
    exact h _ g _ e
  · simp [up,under,eq,Ne.symm eq] at e ⊢
    exact h _ g _ e

theorem Sound.numOK (h : Sound c d r) {y : NumTm} (e : y.wf c = true) :
    (num r y).wf d = true := by
  induction y with
  | var i =>
    simp only [NumTm.wf,num,Bool.and_eq_true,decide_eq_true_eq] at e ⊢
    exact ⟨(ok h.1 _).symm.trans e.1,h.2 _ e.1 _ e.2⟩
  | zero => exact (ok h.1 _).symm.trans e
  | succ _ i => exact i e
  | add _ _ i j | mul _ _ i j =>
    simp only [NumTm.wf,num,Bool.and_eq_true] at e ⊢
    exact ⟨i e.1,j e.2⟩

theorem Same.numEq (h : Same c r q) {y : NumTm} (e : y.wf c = true) :
    num r y = num q y := by
  induction y with
  | var i =>
    simp only [NumTm.wf,Bool.and_eq_true,decide_eq_true_eq] at e
    simp [num,h _ e.1 _ e.2]
  | zero => rfl
  | succ _ i => exact congrArg NumTm.succ (i e)
  | add _ _ i j | mul _ _ i j =>
    simp only [NumTm.wf,Bool.and_eq_true] at e
    simp [num,i e.1,j e.2]

theorem Sound.tmOK (h : Sound c d r) (e : u.has c t = true) : (tm r u).has d t = true := by
  rw [tm_has] at e ⊢
  refine ⟨?_,(tm_ty r u).trans e.2⟩
  cases u with
  | num => exact h.numOK e.1
  | setVar v i =>
    have a := e.1
    simp only [Tm.wf,tm,Bool.and_eq_true,decide_eq_true_eq] at a ⊢
    exact ⟨(ok h.1 _).symm.trans a.1,h.2 _ a.1 _ a.2⟩

theorem Same.tmEq (h : Same c r q) (e : u.has c t = true) : tm r u = tm q u := by
  have a := (tm_has _ _ _).mp e
  cases u with
  | num => exact congrArg Tm.num (h.numEq a.1)
  | setVar v i =>
    have m := a.1
    simp only [Tm.wf,Bool.and_eq_true,decide_eq_true_eq] at m
    simp [tm,h _ m.1 _ m.2]

theorem Sound.fmOK (h : Sound c d r) (e : x.wf c = true) : (fm r x).wf d = true := by
  induction x generalizing c d r with
  | bot => rfl
  | eq | mem =>
    simp only [Fm.wf,fm,Bool.and_eq_true] at e ⊢
    exact ⟨⟨(ok h.1 _).symm.trans e.1.1,h.tmOK e.1.2⟩,h.tmOK e.2⟩
  | neg _ p => exact p h e
  | and _ _ p l | imp _ _ p l | or _ _ p l =>
    simp only [Fm.wf,fm,Bool.and_eq_true] at e ⊢
    exact ⟨p h e.1,l h e.2⟩
  | all _ _ p | ex _ _ p =>
    simp only [Fm.wf,fm,Bool.and_eq_true] at e ⊢
    exact ⟨(ok h.1 _).symm.trans e.1,p (h.upward _) e.2⟩

theorem Same.fmEq (h : Same c r q) (e : x.wf c = true) : fm r x = fm q x := by
  induction x generalizing c r q with
  | bot => rfl
  | eq | mem =>
    simp only [Fm.wf,Bool.and_eq_true] at e
    simp [fm,h.tmEq e.1.2,h.tmEq e.2]
  | neg _ p => exact congrArg Fm.neg (p h e)
  | and _ _ p l | imp _ _ p l | or _ _ p l =>
    simp only [Fm.wf,Bool.and_eq_true] at e
    simp [fm,p h e.1,l h e.2]
  | all _ _ p | ex _ _ p =>
    simp only [Fm.wf,Bool.and_eq_true] at e
    simp [fm,p (h.upward _) e.2]

theorem id_num (x : NumTm) : num idMap x = x := by induction x <;> simp_all [num,idMap]

theorem id_tm (x : Tm) : tm idMap x = x := by
  cases x with
  | num x => exact congrArg Tm.num (id_num x)
  | setVar => rfl

theorem id_up (s : SortTy) : up idMap s = idMap := by
  funext t i
  by_cases g : s = t <;> cases i <;> simp [up,g,idMap,raised]

theorem id_fm (x : Fm) : fm idMap x = x := by
  induction x <;> simp_all [fm,id_up,id_tm]

end Z3Source.Diagram.Ren


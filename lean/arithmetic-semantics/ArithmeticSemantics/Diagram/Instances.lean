import ArithmeticSemantics.Diagram.Pick

import ArithmeticSemantics.Diagram.Model

namespace Z3Source.Diagram.Assign
variable {c d : Ctx} {s t : SortTy} {x : Fm} {r : Map} {u : Tm}
open Ren (ok)

def Sound (c d : Ctx) (r : Map) :=
  c.length = d.length ∧ ∀ t, c.allows t = true → ∀ i, i < c.depth t →
    (tm r (Tm.var t i)).has d t = true

theorem varFits (a : c.allows t = true) {i} (e : i < c.depth t) :
    (Tm.var t i).has c t = true := by
  cases t <;> simp [Tm.var,tm_has,Tm.ty,Tm.wf,NumTm.wf,a,e]

theorem varUp (s t : SortTy) (r : Map) (i : Nat) :
    tm (up r s) (Tm.var t (under s t i)) = (tm r (Tm.var t i)).lift s 0 := by
  cases t with
  | nat => cases s <;> simp [tm,Tm.var,Tm.lift,up,raised,num,under]
  | set a =>
    by_cases e : s = .set a <;> simp [tm,Tm.var,Tm.lift,up,Ren.raised,under,e]

theorem top (r : Map) (s : SortTy) : tm (up r s) (Tm.var s 0) = Tm.var s 0 := by
  cases s <;> simp [Tm.var,tm,num,up,raised,Ren.raised]

theorem Sound.upward (h : Sound c d r) (s : SortTy) :
    Sound (c.push s) (d.push s) (up r s) := by
  refine ⟨by simp [Ctx.push_length,h.1],?_⟩
  intro t g i e
  rw [Ctx.allows_push] at g
  rw [depth g] at e
  by_cases eq : s = t
  · subst s
    cases i with
    | zero =>
      rw [top]
      have a := (ok h.1 t).symm.trans g
      exact varFits (by rwa [Ctx.allows_push]) (by simp [depth a,under])
    | succ i =>
      simp only [under,ite_true,Nat.succ_lt_succ_iff] at e
      have u := lift_tm (h.2 t g i e) t 0
      rw [←varUp] at u
      simpa [under] using u
  · simp only [under,Ne.symm eq,ite_false] at e
    have u := lift_tm (h.2 t g i e) s 0
    rw [←varUp] at u
    simpa [under,eq] using u

theorem Sound.numOK (h : Sound c d r) {y : NumTm} (e : y.wf c = true) :
    (num r.nv y).wf d = true := by
  induction y with
  | var i =>
    simp only [NumTm.wf,Bool.and_eq_true,decide_eq_true_eq] at e
    exact ((tm_has _ _ _).mp (h.2 _ e.1 _ e.2)).1
  | zero => exact (ok h.1 _).symm.trans e
  | succ _ i => exact i e
  | add _ _ i j | mul _ _ i j =>
    simp only [NumTm.wf,num,Bool.and_eq_true] at e ⊢
    exact ⟨i e.1,j e.2⟩

theorem Sound.tmOK (h : Sound c d r) (e : u.has c s = true) : (tm r u).has d s = true := by
  rw [tm_has] at e
  rcases e with ⟨e,rfl⟩
  cases u with
  | num y => exact (tm_has _ _ _).mpr ⟨h.numOK e,rfl⟩
  | setVar a i =>
    simp only [Tm.wf,Bool.and_eq_true,decide_eq_true_eq] at e
    exact h.2 _ e.1 _ e.2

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

theorem all_var0 (r : Map) (s : SortTy) : tm (up r s) (Tm.var0 s) = Tm.var0 s := by
  cases s <;> simp [Tm.var0,tm,num,up,raised,Ren.raised]

theorem extEq (r : Map) (s : SortTy) : fm r (extFormula s) = extFormula s := by
  have e : s ≠ .set s := by
    intro h
    have g := congrArg SortTy.level h
    simp [SortTy.level] at g
  simp only [extFormula,Fm.iff,fm,all_var0]
  simp [tm,up,e,Ren.raised]

theorem compEq (r : Map) (s : SortTy) (x : Fm) :
    fm r (compFormula s x) = compFormula s (fm (up r s) x) := by
  have e : s ≠ .set s := by
    intro h
    have g := congrArg SortTy.level h
    simp [SortTy.level] at g
  have w : tm (up (up r (.set s)) s) (.setVar s 0) = .setVar s 0 := by
    simp [tm,up,e,Ren.raised]
  simp only [compFormula,specFormula,Fm.iff,fm,all_var0,w]
  rw [up_comm r (.set s) s,fm_lift]

theorem oneLift (r : Map) (s : SortTy) :
    comp (up (up r s) s) (bump s 1) = comp (bump s 1) (up r s) := by
  have h := congrArg (fun x => up x s) (bump0 r s)
  simpa only [up_comp,up_bump,under,ite_true] using h

theorem nextEq (r : Map) (x : Fm) :
    fm (up r .nat) x.substSucc = (fm (up r .nat) x).substSucc := by
  unfold Fm.substSucc
  rw [subst0 _ (by rfl),←fm_bump,←fm_bump,←fm_comp,←fm_comp,oneLift]
  simp [tm,num,up,raised]

theorem indEq (r : Map) (x : Fm) : fm r (indFormula x) = indFormula (fm (up r .nat) x) := by
  simp only [indFormula,fm,subst0 _ (show (Tm.num .zero).ty = .nat from rfl),nextEq]
  rfl

theorem paEq (r : Map) (a : PAAxiom) : fm r a.formula = a.formula := by
  cases a <;> simp [PAAxiom.formula,Fm.eqN,fm,tm,num,up,raised,NumTm.lift]

theorem pull {V : Fm → Prop} (law : Logic d V) (h : Sound c d r) :
    Logic c (fun x => V (fm r x)) := by
  have send {s : SortTy} (g : c.allows s = true) : d.allows s = true := (ok h.1 _).symm.trans g
  refine ⟨law.zero,
    fun e => law.neg (h.fmOK e),
    fun e g => law.conj (h.fmOK e) (h.fmOK g),
    fun e g => law.disj (h.fmOK e) (h.fmOK g),
    fun e g => law.arr (h.fmOK e) (h.fmOK g),?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro s x u a b e m
    rw [subst0 r ((tm_has u _ _).mp e).2]
    exact law.inst (send a) ((h.upward _).fmOK b) (h.tmOK e) m
  · intro s x u a b e m
    rw [subst0 r ((tm_has u _ _).mp e).2] at m
    exact law.pack (send a) ((h.upward _).fmOK b) (h.tmOK e) m
  · intro s u a e
    exact law.eqR (send a) (h.tmOK e)
  · intro s x u v a p q b z o
    rw [subst0 r ((tm_has v _ _).mp q).2]
    rw [subst0 r ((tm_has u _ _).mp p).2] at o
    exact law.change (send a) (h.tmOK p) (h.tmOK q) ((h.upward _).fmOK b) z o
  · intro s x a b; rw [compEq]; exact law.comp (send a) ((h.upward _).fmOK b)
  · intro s a; rw [extEq]; exact law.ext (send a)
  · intro x a b; rw [indEq]; exact law.ind (send a) ((h.upward _).fmOK b)
  · intro a u; rw [paEq]; exact law.pa (send a) u

end Z3Source.Diagram.Assign


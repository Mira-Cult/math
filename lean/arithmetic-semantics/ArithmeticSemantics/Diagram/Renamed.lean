import ArithmeticSemantics.Diagram.Reverse

import ArithmeticSemantics.Diagram.Model

namespace Z3Source.Diagram.Ren

variable {c d : Ctx} {r : Map} {s t : SortTy} {x : Fm}

theorem all_var0 (r : Map) (s : SortTy) : tm (up r s) (Tm.var0 s) = Tm.var0 s := by
  cases s <;> simp [Tm.var0,tm,num,up,raised]

theorem extEq (r : Map) (s : SortTy) : fm r (extFormula s) = extFormula s := by
  have e : s ≠ .set s := by
    intro h
    have g := congrArg SortTy.level h
    simp [SortTy.level] at g
  simp only [extFormula,Fm.iff,fm,all_var0]
  simp [tm,up,e,raised]

theorem compEq (r : Map) (s : SortTy) (x : Fm) :
    fm r (compFormula s x) = compFormula s (fm (up r s) x) := by
  have e : s ≠ .set s := by
    intro h
    have g := congrArg SortTy.level h
    simp [SortTy.level] at g
  have w : tm (up (up r (.set s)) s) (.setVar s 0) = .setVar s 0 := by
    simp [tm,up,e,raised]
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
  cases a <;> simp [PAAxiom.formula,Fm.eqN,fm,tm,num,up,raised]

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

end Z3Source.Diagram.Ren


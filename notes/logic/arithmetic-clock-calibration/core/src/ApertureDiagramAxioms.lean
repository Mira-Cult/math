import ApertureDiagramLogic

/-! Truth of the primitive axiom schemata at the maximal worlds. -/
namespace Z3Source.Diagram
variable {c : Ctx} {s t : SortTy} {x : Fm}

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
    have := congrArg SortTy.level e
    simp [SortTy.level] at this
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

namespace World
variable (w : World c)

theorem comp (h : c.allows (.set s) = true) (b : x.wf (c.push s) = true) :
    w.yes (compFormula s x) :=
  w.theoremOf (by simp only [compFormula,Fm.wf,Bool.and_eq_true]; exact ⟨h,specFits h b⟩)
    ⟨.comp s x,by simp [infer,h,b,SeqOf]⟩

theorem ext (h : c.allows (.set s) = true) : w.yes (extFormula s) :=
  w.theoremOf (extFits h) ⟨.ext s,by simp [infer,h,SeqOf]⟩

theorem ind (h : c.allows .nat = true) (b : x.wf (c.push .nat) = true) :
    w.yes (indFormula x) :=
  w.theoremOf (indFits h b) ⟨.ind x,by simp [infer,h,b,SeqOf]⟩

theorem pa (h : c.allows .nat = true) (a : PAAxiom) : w.yes a.formula :=
  w.theoremOf (paFits h a) ⟨.pa a,by simp [infer,h,SeqOf]⟩

end World
end Z3Source.Diagram

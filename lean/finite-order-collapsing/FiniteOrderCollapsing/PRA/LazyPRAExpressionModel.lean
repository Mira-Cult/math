import FiniteOrderCollapsing.PRA.LazyPRAModelFollow
set_option linter.unusedSimpArgs false
namespace FiniteTrace.LazyNumeric
open Aperture.Bridge Aperture.Code Aperture.PRA Aperture.PRA.Packed Aperture.PRA.Packed.Rows
attribute [local instance] Classical.propDecidable
noncomputable section
variable {M : Type} [Ops M] [Model M]

def exprM (e : M) := PRCourse.courseM expressionStep e
def exprOKM (e : M) := exprM e≠Z
theorem nodeTagEq {t u : Nat} {fs gs : List M} (h : nodeM t fs=nodeM u gs) : t=u := by
  have hh := congrArg (fieldM 0) h
  simp only [fieldNodeListM,List.getElem?_cons_zero,Option.getD_some,litEqIff] at hh
  exact hh
theorem exprNodeNe {t u : Nat} {fs gs : List M} (h : t≠u) : nodeM t fs≠nodeM u gs := fun e => h (nodeTagEq e)
theorem exprEquationM (e : M) : exprM e=
  let a := fieldM 1 e
  let b := fieldM 2 e
  if e=nodeM 0 [a] then O else if e=nodeM 1 [a] then exprM a
  else if e=nodeM 2 [a,b] then if exprM a=Z then Z else exprM b
  else if e=nodeM 3 [] then O else Z := by
  unfold exprM
  rw [PRCourse.courseEqM]
  unfold at2 expressionStep
  simp only [eqIfE',chooseE,condIf,mkPRE,numPRE,List.map_cons,List.map_nil,Equations.proj,Equations.zero,push,Fin.cases_zero]
  simp only [fieldE',Equations.proj,push,Fin.cases_zero]
  let a := fieldM 1 e
  let b := fieldM 2 e
  let tab := PRCourse.tableM expressionStep e
  change (if e=nodeM 0 [a] then O else if e=nodeM 1 [a] then at2 (PRCourse.prev (field 1 (.proj 0))) e tab
    else if e=nodeM 2 [a,b] then if at2 (PRCourse.prev (field 1 (.proj 0))) e tab=Z then Z else at2 (PRCourse.prev (field 2 (.proj 0))) e tab
    else if e=nodeM 3 [] then O else Z)=(if e=nodeM 0 [a] then O else if e=nodeM 1 [a] then PRCourse.courseM expressionStep a else if e=nodeM 2 [a,b] then if PRCourse.courseM expressionStep a=Z then Z else PRCourse.courseM expressionStep b else if e=nodeM 3 [] then O else Z)
  by_cases h0 : e=nodeM 0 [a]
  · simp only [ite_eq_left h0]
  · simp only [ite_eq_right h0]
    by_cases h1 : e=nodeM 1 [a]
    · simp only [ite_eq_left h1]
      have hlt : a<ₚ e := by rw [h1];exact nodeFieldLt 1 [a] a (by simp)
      have he := PRCourse.prevCorrectM expressionStep (field 1 (.proj 0)) e (show at2 (field 1 (.proj 0)) e tab<ₚ e from by
        unfold at2;simpa only [fieldE',Equations.proj,push,Fin.cases_zero] using hlt)
      simpa only [at2,fieldE',Equations.proj,push,Fin.cases_zero] using he
    · simp only [ite_eq_right h1]
      by_cases h2 : e=nodeM 2 [a,b]
      · simp only [ite_eq_left h2]
        have ha : a<ₚ e := by rw [h2];exact nodeFieldLt 2 [a,b] a (by simp)
        have hb : b<ₚ e := by rw [h2];exact nodeFieldLt 2 [a,b] b (by simp)
        have h1' := PRCourse.prevCorrectM expressionStep (field 1 (.proj 0)) e (show at2 (field 1 (.proj 0)) e tab<ₚ e from by
          unfold at2;simpa only [fieldE',Equations.proj,push,Fin.cases_zero] using ha)
        have h2' := PRCourse.prevCorrectM expressionStep (field 2 (.proj 0)) e (show at2 (field 2 (.proj 0)) e tab<ₚ e from by
          unfold at2;simpa only [fieldE',Equations.proj,push,Fin.cases_zero] using hb)
        rw [h1',h2']
        simp only [at2,fieldE',Equations.proj,push,Fin.cases_zero]
        rfl
      · simp only [ite_eq_right h2]

inductive ExprViewM : M → Prop where
  | var (i : M) : ExprViewM (nodeM 0 [i])
  | lam (b : M) : exprOKM b → ExprViewM (nodeM 1 [b])
  | app (f x : M) : exprOKM f → exprOKM x → ExprViewM (nodeM 2 [f,x])
  | draw : ExprViewM (nodeM 3 [])

theorem exprInvM (e : M) (h : exprOKM e) : ExprViewM e := by
  unfold exprOKM at h
  rw [exprEquationM] at h
  dsimp only at h
  split at h
  · rename_i he;rw [he];exact .var _
  · split at h
    · rename_i he;exact he ▸ .lam _ h
    · split at h
      · rename_i he
        split at h
        · exact False.elim (h rfl)
        · rename_i hf
          exact he ▸ .app _ _ hf h
      · split at h
        · rename_i he;rw [he];exact .draw
        · exact False.elim (h rfl)

theorem exprBuildM {e : M} (h : ExprViewM e) : exprOKM e := by
  unfold exprOKM
  rw [exprEquationM]
  cases h with
  | var n =>
    simp only [fieldNodeListM,List.getElem?_cons_succ,List.getElem?_cons_zero,Option.getD_some,eq_self,ite_true]
    exact Equations.nz _
  | lam b hb =>
    have h0 : nodeM 1 [b]≠nodeM 0 [b] := exprNodeNe (by decide)
    simp only [fieldNodeListM,List.getElem?_cons_succ,List.getElem?_cons_zero,Option.getD_some,h0,ite_false,eq_self,ite_true]
    exact hb
  | app f x hf hx =>
    have h0 : nodeM 2 [f,x]≠nodeM 0 [f] := exprNodeNe (by decide)
    have h1 : nodeM 2 [f,x]≠nodeM 1 [f] := exprNodeNe (by decide)
    simp only [fieldNodeListM,List.getElem?_cons_succ,List.getElem?_cons_zero,Option.getD_some,h0,h1,ite_false,eq_self,ite_true,hf]
    rw [ite_eq_right (show exprM f≠Z from hf)]
    exact hx
  | draw =>
    have h0 : (nodeM 3 [] : M)≠nodeM 0 [Z] := exprNodeNe (by decide)
    have h1 : (nodeM 3 [] : M)≠nodeM 1 [Z] := exprNodeNe (by decide)
    have h2 : (nodeM 3 [] : M)≠nodeM 2 [Z,Z] := exprNodeNe (by decide)
    simp only [fieldNodeListM,List.getElem?_cons_succ,List.getElem?_cons_zero,Option.getD_some,List.getElem?_nil,Option.getD_none,h0,h1,h2,ite_false,eq_self,ite_true]
    exact Equations.nz _

theorem closedGuardM (e : M) (h : at1 closedSourcePR e=O) : exprOKM e ∧ widthM e=Z := by
  unfold at1 closedSourcePR at h
  simp only [chooseE,condIf,numPRE,Equations.zero] at h
  change (if exprM e=Z then Z else if widthM e=Z then O else Z)=O at h
  split at h
  · exact False.elim (Equations.nz _ h.symm)
  · rename_i he
    split at h
    · rename_i hw;exact ⟨he,hw⟩
    · exact False.elim (Equations.nz _ h.symm)

#print axioms exprEquationM
#print axioms exprInvM
#print axioms exprBuildM
#print axioms closedGuardM
end
end FiniteTrace.LazyNumeric


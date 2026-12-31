import L2Logic.PRRecNext

/-! Literal arithmetic induction over the original finite trace
invariant, with one fixed fresh stage variable. -/
set_option autoImplicit false
set_option warningAsError true
namespace L2Logic.ACA0.Context.RecFrame
open L2Logic.L2 PALogic.Spec.PA PALogic.PAControls
variable {T : L2.Form→Prop}

def StageFresh (F : RecFrame) (x : Nat) : Prop :=
  x∉F.witnessAvoid ∧ x∉F.initial.freeNumVars ∧ x∉F.step.freeNumVars

theorem stageSubst (F : RecFrame) {x : Nat} (fresh : F.StageFresh x) (t : Term) :
    (F.stateEx (.var x)).subst0 x t=F.stateEx t := by
  have no : x∉F.names := fun h=>fresh.1 (by simp [witnessAvoid,h])
  have h11 : x≠11:=fun eq=>no (by simp [names,eq])
  have hB : F.B≠x:=fun eq=>no (by simp [names,eq])
  have hC : F.C≠x:=fun eq=>no (by simp [names,eq])
  have hI : x≠F.I:=fun eq=>no (by simp [names,eq])
  have hU : x≠F.U:=fun eq=>no (by simp [names,eq])
  have hV : x≠F.V:=fun eq=>no (by simp [names,eq])
  simp only [stateEx,L2.Form.ex0,L2.Form.subst0,ite_eq_right hB,ite_eq_right hC,
    stateSubst F _ _ _ _ _ h11 hI hU hV fresh.2.1 fresh.2.2,Term.subst,ite_true]

theorem stateBoundSubset (F : RecFrame) (k : Term) {x : Nat} (h : x∈boundNums (F.stateEx k)) :
    x∈F.witnessAvoid := by
  simp [stateEx,state,init,initBody,moves,move,moveBody,L2.Form.ex0,L2.Form.and,boundNums,
    witnessAvoid,names,betaL2,PALogic.Spec.TraceEncoding.betaForm,
    PALogic.Spec.PA.Form.and,PALogic.Spec.PA.Form.bEx,PALogic.Spec.PA.Form.ex,ofPA] at *
  rcases h with e|e|e|e|e|e|e|e|e|e
  all_goals first | subst_vars; simp | simp_all

theorem allStages (F : RecFrame) (ready : F.Ready) {x : Nat} (fresh : F.StageFresh x)
    (initialTotal : D T [] (.ex0 F.U F.initial))
    (stepTotal : D T [] (.all0 F.I (.all0 F.U (.ex0 F.V F.step)))) :
    D T [] (.all0 x (F.stateEx (.var x))) := by
  let k:=Term.var x
  let p:=F.stateEx k
  have hx:=witnessVar F fresh.1
  have h0 : SafeSubst0 x .zero p := safeTermNoBind _ _ _ (by intro v hv; simp [Term.vars])
  have hS : SafeSubst0 x (.succ k) p := safeTermNoBind _ _ _ (by
    intro v hv ht
    have e : v=x:=by simpa [k,Term.vars] using ht
    exact fresh.1 (e ▸ stateBoundSubset F k hv))
  have b : D T [] (p.subst0 x .zero) := by
    rw [stageSubst F fresh]; exact baseState F ready initialTotal
  have step : D T [p] (p.subst0 x (.succ k)) := by
    rw [stageSubst F fresh]
    exact nextState ready hx stepTotal (contextOne (stateExClean ready hx.1)) (hyp (by simp [p]))
  have arith : IsArith p:=by
    simp [p,stateEx,L2.Form.ex0,IsArith,stateArith F ready]
  exact induction arith h0 hS b step (by simp)

#print axioms allStages
end L2Logic.ACA0.Context.RecFrame

import L2Logic.PRGraphInduction
import L2Logic.PRGraphSuccessor
import L2Logic.PRGraphCompose

/-! Identify the actual arithmetic-coding addition program with the
ordinary PA addition symbol by original object-level induction. -/
set_option autoImplicit false
set_option warningAsError true
namespace L2Logic.ACA0.Context
open L2Logic.L2 PALogic.Spec.PA PALogic.PAControls PALogic.PRRepresentation Aperture.Bridge Aperture.Code
variable {T : L2.Form→Prop} {Γ : List L2.Form}

theorem graphPlus (x y : Term) : D T [] (graph plus (Fin.cases y (Fin.cases x Fin.elim0)) (.add x y)) := by
  let v:=freshVar x.vars
  have vf : v∉x.vars:=freshVar_not_mem x.vars
  let ts : Fin 2→Term:=Fin.cases (.var v) (Fin.cases x Fin.elim0)
  let O:=Term.add x (.var v)
  have substArgs (a : Term) : (fun i=>(ts i).subst v a)=Fin.cases a (Fin.cases x Fin.elim0) := by
    funext i
    refine Fin.cases ?_ (fun j=>?_) i
    · simp [ts,Term.subst]
    · refine Fin.cases ?_ (fun z=>Fin.elim0 z) j
      exact term_subst_of_not_mem _ _ _ vf
  have substOut (a : Term) : O.subst v a=.add x a := by
    simp [O,Term.subst,term_subst_of_not_mem x v a vf]
  have b : D T [] (graph plus (fun i=>(ts i).subst v .zero) (O.subst v .zero)) := by
    rw [substArgs,substOut]
    unfold plus
    exact graphRecZeroIntro (.proj 0) (inc (.proj 0)) (Fin.cases x Fin.elim0) (.add x .zero)
      (eqSymm (lift (.ax (.pa3 x))))
  have s : D T [] (.imp (graph plus ts O) (graph plus (fun i=>(ts i).subst v (.succ (.var v))) (O.subst v (.succ (.var v))))) := by
    rw [substArgs,substOut]
    apply introImp
    let Δ:=[graph plus ts O]
    have old : D T Δ (graph plus ts O):=hyp (by simp [Δ])
    let stepArgs : Fin 3→Term:=Fin.cases O (Fin.cases (.var v) (Fin.cases x Fin.elim0))
    have graphStep : D T Δ (graph (inc (.proj 0)) stepArgs (.succ O)) :=
      graphCompIntro .succ (fun _=>.proj 0) stepArgs (fun _=>O) (.succ O) (fun _=>eqRefl _) (eqRefl _)
    have next : D T Δ (graph plus (Fin.cases (.succ (.var v)) (Fin.cases x Fin.elim0)) (.succ O)) :=
      graphRecSuccIntro (.proj 0) (inc (.proj 0)) (Fin.cases x Fin.elim0) (.var v) O (.succ O) old graphStep
    exact graphEqOutput plus _ (eqSymm (lift (.ax (.pa4 x (.var v))))) next
  have d:=graphInduction plus ts O v y b s
  rw [substArgs,substOut] at d
  exact d

theorem graphPlusEquiv (x y z : Term) :
    D T Γ (graph plus (Fin.cases y (Fin.cases x Fin.elim0)) z) ↔ D T Γ (.eq (.add x y) z) := by
  have d : D T Γ (graph plus (Fin.cases y (Fin.cases x Fin.elim0)) (.add x y)) := weaken (graphPlus x y) (by simp)
  exact ⟨fun e=>compileFunctional plus Γ _ _ _ d e,fun e=>graphEqOutput plus _ e d⟩

#print axioms graphPlusEquiv
end L2Logic.ACA0.Context

import L2Logic.PRGraphAddition
import L2Logic.ArithmeticRing
import PALogic.NumericCheck.PATermPR
set_option autoImplicit false
set_option warningAsError true
namespace L2Logic.ACA0.Context
open L2Logic.L2 PALogic.Spec.PA PALogic.PAControls PALogic.PRRepresentation Aperture.Bridge Aperture.Code
open PALogic.Spec.PA.NumericSyntax (mulPR)
variable {T : L2.Form→Prop} {Γ : List L2.Form}
/-- The exact numerical PA evaluator multiplication symbol is interpreted by
ordinary arithmetic multiplication in the original source calculus. -/
theorem graphMul (x y : Term) : D T [] (graph mulPR (Fin.cases y (Fin.cases x Fin.elim0)) (.mul x y)) := by
  let v:=freshVar x.vars
  have vf : v∉x.vars:=freshVar_not_mem x.vars
  let ts : Fin 2→Term:=Fin.cases (.var v) (Fin.cases x Fin.elim0)
  let O:=Term.mul x (.var v)
  have substArgs (a : Term) : (fun i=>(ts i).subst v a)=Fin.cases a (Fin.cases x Fin.elim0) := by
    funext i
    refine Fin.cases ?_ (fun j=>?_) i
    · simp [ts,Term.subst]
    · refine Fin.cases ?_ (fun z=>Fin.elim0 z) j
      exact term_subst_of_not_mem _ _ _ vf
  have substOut (a : Term) : O.subst v a=.mul x a := by
    simp [O,Term.subst,term_subst_of_not_mem x v a vf]
  have b : D T [] (graph mulPR (fun i=>(ts i).subst v .zero) (O.subst v .zero)) := by
    rw [substArgs,substOut]
    unfold mulPR
    exact graphRecZeroIntro .zero (add (.proj 0) (.proj 2)) (Fin.cases x Fin.elim0) (.mul x .zero)
      (eqSymm (lift (.ax (.pa5 x))))
  have s : D T [] (.imp (graph mulPR ts O) (graph mulPR (fun i=>(ts i).subst v (.succ (.var v))) (O.subst v (.succ (.var v))))) := by
    rw [substArgs,substOut]
    apply introImp
    let Δ:=[graph mulPR ts O]
    have old : D T Δ (graph mulPR ts O):=hyp (by simp [Δ])
    let stepArgs : Fin 3→Term:=Fin.cases O (Fin.cases (.var v) (Fin.cases x Fin.elim0))
    let vals : Fin 2→Term := Fin.cases x (Fin.cases O Fin.elim0)
    let prArgs : Fin 2→PR 3 := Fin.cases (.proj 2) (fun _=>.proj 0)
    have graphStep : D T Δ (graph (add (.proj 0) (.proj 2)) stepArgs (.add O x)) := by
      change D T Δ (graph (.comp plus prArgs) stepArgs (.add O x))
      exact graphCompIntro plus prArgs stepArgs vals _ (fun i=>by
        refine Fin.cases ?_ (fun j=>Fin.cases ?_ (fun z=>Fin.elim0 z) j) i <;> exact eqRefl _) (weaken (graphPlus O x) (by simp))
    have next : D T Δ (graph mulPR (Fin.cases (.succ (.var v)) (Fin.cases x Fin.elim0)) (.add O x)) :=
      graphRecSuccIntro .zero (add (.proj 0) (.proj 2)) (Fin.cases x Fin.elim0) (.var v) O _ old graphStep
    exact graphEqOutput mulPR _ (eqSymm (lift (.ax (.pa6 x (.var v))))) next
  have d:=graphInduction mulPR ts O v y b s
  rw [substArgs,substOut] at d
  exact d

theorem graphMulForward (x y:Term) : D T [] (graph mulPR (Fin.cases x (Fin.cases y Fin.elim0)) (.mul x y)) :=
  graphEqOutput mulPR _ (lift (mulComm y x)) (graphMul y x)
#print axioms graphMulForward
end L2Logic.ACA0.Context

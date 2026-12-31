import PRAL2BridgeMathlib436.LiteralSyntaxGraph
import L2Logic.PRGraphInduction
import L2Logic.PRGraphAddition
import L2Logic.ArithmeticRing

/-! The exact multiplication PR used by the coded term evaluator is
the original PA multiplication operation in the object calculus. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2000000
namespace L2Logic.CodedOmega.Literal.L2Transfer
open L2Logic.L2 L2Logic.ACA0.Context PALogic.Spec.PA PALogic.PAControls PALogic.PRRepresentation Aperture.Bridge Aperture.Code
variable {T : L2.Form→Prop} {Γ : List L2.Form}

theorem timesGraphRight (x y : Term) : D T [] (graph timesPR (Fin.cases x (Fin.cases y Fin.elim0)) (.mul y x)) := by
  let v:=freshVar y.vars
  have vf : v∉y.vars:=freshVar_not_mem y.vars
  let ts : Fin 2→Term:=Fin.cases (.var v) (Fin.cases y Fin.elim0)
  let O:=Term.mul y (.var v)
  have substArgs (a : Term) : (fun i=>(ts i).subst v a)=Fin.cases a (Fin.cases y Fin.elim0) := by
    funext i
    refine Fin.cases ?_ (fun j=>?_ ) i
    · simp [ts,Term.subst]
    · refine Fin.cases ?_ (fun z=>Fin.elim0 z) j
      exact term_subst_of_not_mem _ _ _ vf
  have substOut (a : Term) : O.subst v a=.mul y a := by
    simp [O,Term.subst,term_subst_of_not_mem y v a vf]
  have b : D T [] (graph timesPR (fun i=>(ts i).subst v .zero) (O.subst v .zero)) := by
    rw [substArgs,substOut]
    unfold timesPR
    exact graphRecZeroIntro .zero (add (.proj 0) (.proj 2)) (Fin.cases y Fin.elim0) (.mul y .zero)
      (eqSymm (lift (.ax (.pa5 y))))
  have s : D T [] (.imp (graph timesPR ts O) (graph timesPR (fun i=>(ts i).subst v (.succ (.var v))) (O.subst v (.succ (.var v))))) := by
    rw [substArgs,substOut]
    apply introImp
    let Δ:=[graph timesPR ts O]
    have old : D T Δ (graph timesPR ts O):=hyp (by simp [Δ])
    let stepArgs : Fin 3→Term:=Fin.cases O (Fin.cases (.var v) (Fin.cases y Fin.elim0))
    have ep : D T Δ (graph plus (Fin.cases y (Fin.cases O Fin.elim0)) (.add O y)):=weaken (graphPlus O y) (by simp)
    let ps : Fin 2→PR 3:=Fin.cases (.proj 2) (Fin.cases (.proj 0) Fin.elim0)
    let zs : Fin 2→Term:=Fin.cases y (Fin.cases O Fin.elim0)
    have ds:∀ i,D T Δ (graph (ps i) stepArgs (zs i)):=by
      intro i
      refine Fin.cases (motive:=fun i=>D T Δ (graph (ps i) stepArgs (zs i))) (eqRefl y)
        (fun j=>Fin.cases (eqRefl O) (fun z=>Fin.elim0 z) j) i
    have graphStep : D T Δ (graph (add (.proj 0) (.proj 2)) stepArgs (.add O y)) :=
      (graphCompValues plus ps stepArgs zs (.add O y) ds).mpr ep
    have next : D T Δ (graph timesPR (Fin.cases (.succ (.var v)) (Fin.cases y Fin.elim0)) (.add O y)) :=
      graphRecSuccIntro .zero (add (.proj 0) (.proj 2)) (Fin.cases y Fin.elim0) (.var v) O (.add O y) old graphStep
    exact graphEqOutput timesPR _ (eqSymm (lift (.ax (.pa6 y (.var v))))) next
  have d:=graphInduction timesPR ts O v x b s
  rw [substArgs,substOut] at d
  exact d

theorem timesGraph (x y : Term) : D T Γ (graph timesPR (Fin.cases x (Fin.cases y Fin.elim0)) (.mul x y)) := by
  exact graphEqOutput timesPR _ (lift (L2Logic.ACA0.Context.mulComm y x)) (weaken (timesGraphRight x y) (by simp))

#print axioms timesGraph
end L2Logic.CodedOmega.Literal.L2Transfer

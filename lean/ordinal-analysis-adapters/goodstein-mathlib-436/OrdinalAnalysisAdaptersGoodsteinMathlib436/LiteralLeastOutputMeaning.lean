import OrdinalAnalysisAdaptersGoodsteinMathlib436.LiteralLeastOutput

/-! Exact standard semantics of the literal least-receipt/output graph.
This is the very same formula used by the source totality theorem. -/
set_option autoImplicit false
set_option warningAsError true
namespace OrdinalProperties.Goodstein.Coded
open L2Logic.L2 L2Logic.Arithmetized L2Logic.Indexed L2Logic.CodedOmega.Literal.L2Transfer
open PALogic.Spec.PA Aperture.Bridge Aperture.Code

theorem leastOutputBodyMeaning {U:Type} (M:U→Nat→Prop) (s:IndexEnv U)
    (p output:PR 2) (x w y:Nat) :
    Relation.holds M s (leastOutputBody p output) (v3 y w x) ↔
      test (leastAccept p) w x=1 ∧ output.eval (v2 x w)=y := by
  rw [leastOutputBody,Relation.holds_and]
  simp only [Relation.holds,relEq,runEq,runTwo,PR.eval.eq_3,runConstant,PR.eval.eq_1,v3_0,v3_1,v3_2]
  have eq:test output x w=output.eval (v2 x w):=by
    unfold test
    congr 1
    funext i
    exact Fin.cases rfl (fun j=>Fin.cases rfl (fun z=>Fin.elim0 z) j) i
  rw [eq]
  by_cases h:output.eval (v2 x w)=y <;> simp [h]

theorem leastOutputFormulaMeaning {U:Type} (M:U→Nat→Prop) (s:IndexEnv U) (a:Env)
    (p output:PR 2) (x w y:Nat) :
    ((leastOutputBody p output).compile (v3 (Term.num y) (Term.num w) (Term.num x))).holdsIndexed M a s ↔
      test (leastAccept p) w x=1 ∧ output.eval (v2 x w)=y := by
  rw [Relation.compile_holds]
  have args:(fun i=>(v3 (Term.num y) (Term.num w) (Term.num x) i).eval a)=v3 y w x:=by
    funext i
    refine Fin.cases ?_ (fun j=>Fin.cases ?_ (fun k=>Fin.cases ?_ (fun z=>Fin.elim0 z) k) j) i
    · change (Term.num y).eval a=y; exact PALogic.PATrace.eval_num _ _
    · change (Term.num w).eval a=w; exact PALogic.PATrace.eval_num _ _
    · change (Term.num x).eval a=x; exact PALogic.PATrace.eval_num _ _
  rw [args]
  exact leastOutputBodyMeaning M s p output x w y

#print axioms leastOutputFormulaMeaning
end OrdinalProperties.Goodstein.Coded

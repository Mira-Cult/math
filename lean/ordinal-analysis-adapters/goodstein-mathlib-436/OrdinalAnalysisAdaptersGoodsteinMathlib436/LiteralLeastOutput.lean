import OrdinalAnalysisAdaptersGoodsteinMathlib436.LiteralLeastBox
import PRAL2BridgeMathlib436.LiteralLeastOutputBody
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 400000
namespace OrdinalProperties.Goodstein.Coded
open L2Logic.CodedOmega.Literal.L2Transfer L2Logic.Arithmetized L2Logic.ACA0.Context L2Logic.L2 PALogic.Spec.PA Aperture.Bridge
variable {T:L2Logic.L2.Form→Prop}

def leastBoxOutputTotality (extra:PALogic.Spec.PA.Form) (d:PR 3) (output:PR 2) : L2Logic.L2.Form :=
  (Relation.all (Relation.ex (Relation.ex (leastOutputBody (boxAccept extra d) output)))).compile Fin.elim0

theorem omegaLeastBoxOutputTotal (omegaProof:L2Logic.ACA0.Derives T omegaSentence)
    (extra:PALogic.Spec.PA.Form) (d:PR 3) (output:PR 2) (closed:(extraFormula extra).freeNumVars=[])
    (extraProof:L2Logic.ACA0.Derives T (extraFormula extra)) :
    L2Logic.ACA0.Derives T (leastBoxOutputTotality extra d output) := by
  let r:=Relation.ex (Relation.ex (leastOutputBody (boxAccept extra d) output))
  have z:D T [] ((Relation.all r).compile Fin.elim0):=by
    apply Relation.allCompileIntroFresh (T:=T) (Γ:=[]) r Fin.elim0 []
    intro x _ _ _
    have all:D T [] (leastBoxTotalityFormula extra d):=lift (omegaLeastBoxSearchTotal omegaProof extra d closed extraProof)
    have hex:=Relation.allCompileElim (Relation.ex (.check (Aperture.Code.leastAccept (boxAccept extra d)))) Fin.elim0 (.var x) all
    have e:(Fin.cases (Term.var x) Fin.elim0 : Fin 1→Term)=(fun _=>.var x):=by
      funext i;exact Fin.cases rfl (fun j=>Fin.elim0 j) i
    rw [e] at hex ⊢
    exact leastOutputTotal (boxAccept extra d) output (.var x) hex
  exact z

#print axioms omegaLeastBoxOutputTotal
end OrdinalProperties.Goodstein.Coded

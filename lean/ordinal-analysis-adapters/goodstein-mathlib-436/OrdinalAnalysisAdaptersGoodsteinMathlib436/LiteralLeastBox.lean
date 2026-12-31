import OrdinalAnalysisAdaptersGoodsteinMathlib436.LiteralCertifiedBox
import PRAL2BridgeMathlib436.LiteralLeastReceiptObject

/-! Closed original arithmetic totality of the canonical least finite-box
evaluation certificate, not just existence of some box witness. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 400000
namespace OrdinalProperties.Goodstein.Coded
open L2Logic.CodedOmega L2Logic.CodedOmega.Literal L2Logic.CodedOmega.Literal.L2Transfer
open L2Logic.Arithmetized L2Logic.L2 L2Logic.ACA0.Context PALogic.Spec.PA PALogic.PAControls PALogic.PRRepresentation Aperture.Bridge Aperture.Code LogicCommon.Hilbert
variable {T : L2Logic.L2.Form→Prop}

def boxAccept (extra:PALogic.Spec.PA.Form) (d:PR 3) : PR 2 := two (boxCheck extra d) (.proj 1) (.proj 0)

def leastBoxTotalityFormula (extra:PALogic.Spec.PA.Form) (d:PR 3) : L2Logic.L2.Form :=
  (Relation.all (Relation.ex (.check (leastAccept (boxAccept extra d))))).compile Fin.elim0

theorem omegaLeastBoxSearchTotal (omegaProof:L2Logic.ACA0.Derives T omegaSentence)
    (extra:PALogic.Spec.PA.Form) (d:PR 3) (closed:(extraFormula extra).freeNumVars=[])
    (extraProof:L2Logic.ACA0.Derives T (extraFormula extra)) :
    L2Logic.ACA0.Derives T (leastBoxTotalityFormula extra d) := by
  let r:=Relation.ex (.check (leastAccept (boxAccept extra d)))
  have z:D T [] ((Relation.all r).compile Fin.elim0):=by
    apply Relation.allCompileIntroFresh (T:=T) (Γ:=[]) r Fin.elim0 []
    intro x _ _ _
    have all:D T [] (boxTotalityFormula extra d):=lift (omegaBoxSearchTotal omegaProof extra d closed extraProof)
    have hex:=Relation.allCompileElim (Relation.ex (boxBody extra d)) Fin.elim0 (.var x) all
    have e:(Fin.cases (Term.var x) Fin.elim0 : Fin 1→Term)=(fun _=>.var x):=by
      funext i;exact Fin.cases rfl (fun j=>Fin.elim0 j) i
    rw [e] at hex ⊢
    exact leastReceiptExists (boxAccept extra d) (.var x) hex
  exact z

#print axioms omegaLeastBoxSearchTotal
end OrdinalProperties.Goodstein.Coded

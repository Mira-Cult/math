import OriginalSeedRecoder.Transport.SourceFinishBy
import OriginalSeedRecoder.Transport.SourceTransportSet

/-! Primitive-recursive contradiction descent in the native history order.
    The antecedent checks the raw proof *alone*. The printer and its
    certificate are closed numerical operations, not hypotheses.

    The conclusions are derivability in the specified quantifier-free
    arithmetic calculus, not merely validity for the standard naturals.
    No well-foundedness assertion or semantic truth of source formulas
    is an assumption of any of the endpoints below. -/
namespace Aperture.PRA.Finite.Expr.Plain.Finish
open Bridge Graded.PrimitiveDescent DescentReview Object

theorem positive : Positive Relay.transportSCert :=
  fun _ _ _ => ⟨Relay.qTransportSCert, fun {_ _ _ _ _ _ _ _ _ _ _ _ _} o e m l n c w k h u f =>
    Relay.transportS o e m l n c w k h u f⟩

theorem lawsChecked : Laws (dispatch29 (part24 Relay.transportSCert) Relay.transportSCert) :=
  lawsBy positive

def ticketProof : PR 1 := sourceRows (part24 Relay.transportSCert) Relay.transportSCert

theorem startsChecked : Data.Passage.Source Q.uniform Walk.buildCode ticketProof :=
  startsBy positive

theorem uniformChecked :
    Derives Object.plain [] (Data.Passage.conclusion Q.uniform Walk.buildCode) :=
  uniformBy positive

theorem atGradeChecked (g : Nat) :
    Derives Object.plain [] (Data.Passage.fixedConclusion Q.uniform Walk.buildCode g) :=
  atGradeBy positive g

theorem secondOrderChecked :
    Derives Object.plain [] (Data.Passage.fixedConclusion Q.uniform Walk.buildCode 0) :=
  atGradeChecked 0

#print axioms positive
#print axioms lawsChecked
#print axioms ticketProof
#print axioms startsChecked
#print axioms uniformChecked
#print axioms atGradeChecked
#print axioms secondOrderChecked
end Aperture.PRA.Finite.Expr.Plain.Finish

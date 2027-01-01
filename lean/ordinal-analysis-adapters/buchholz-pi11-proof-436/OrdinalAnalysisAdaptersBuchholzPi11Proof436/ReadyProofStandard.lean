import OrdinalAnalysisAdaptersBuchholzPi11Proof436.ReadyProofArithmetic
set_option autoImplicit false
set_option warningAsError true
namespace ParameterFreeReaders.Buchholz.ID.ND.ReadyProof
open Candidates Aperture.Bridge
variable {B:Bank}{history:PR 2}{op:PR 3}{Γ Δ:Sequent}{A C:Formula}
def weakenS (h:Γ.Sub Δ)(d:S B history op Γ):S B history op Δ:=
  ⟨StandardProof.weaken h d.val,PRAReady.weaken h d.val d.property⟩
def allS (Γ:Sequent)(A:Formula)(d:S B history op (A::Γ.map (Formula.rename Nat.succ))):S B history op (.all A::Γ):=
  ⟨StandardProof.all Γ A d.val,PRAReady.all Γ A d.val d.property⟩
def mergeDisjS (Γ:Sequent)(A C:Formula)(d:S B history op (C::A::Γ)):S B history op (.disj A C::Γ):=
  ⟨ParameterFreeReaders.Buchholz.ID.ND.mergeDisj Γ A C d.val,PRAReady.mergeDisj Γ A C d.val d.property⟩
def cutS (Γ:Sequent)(A:Formula)(d:S B history op (A::Γ))(e:S B history op (A.neg::Γ)):S B history op Γ:=
  ⟨StandardProof.cut Γ A d.val e.val,PRAReady.cut Γ A d.val e.val d.property e.property⟩
def leastS (i:Nat)(A:Formula)(t:NTerm)(hi:i<B.operators.length):S B history op [.row i t false,B.closureFailure i A,A.at t]:=
  ⟨StandardProof.least i A t hi,PRAReady.least i A t hi⟩
end ParameterFreeReaders.Buchholz.ID.ND.ReadyProof

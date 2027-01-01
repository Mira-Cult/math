import OrdinalAnalysisAdaptersPAClockReflection436.SourceExistsLogic
set_option autoImplicit false
set_option warningAsError true
namespace PALogic.Spec.PA.Certificate.NumericalCheck.Model
open Aperture.PRA Aperture.Code Aperture.Bridge
open PALogic.Spec.PA.NumericSyntax.SigmaReceipt.Model (ctxLaw2 ctxLaw2Valid)
open PALogic.Spec.PA.NumericSyntax.Model
variable {M:Type} [Ops M] [Aperture.PRA.Model M] {k:Nat}

/-- Apply a genuine constructor law to the numerical constructor graph
and the supplied quantified receipt witness under the native source
implication. Common to the existential and bounded universal cases. -/
def quantifiedReceiptAssembly (g p A W R ca cW law:PR k):PR k:=
  let h:=mkAnd g p
  let hW:=ctxApplyNested h g p W (andLeftProof g p) (andRightProof g p) cW
  curryProof g p R (ctxLaw2 h A W R (weakenCode h A ca) hW law)

theorem quantifiedReceiptAssemblyValid (g p A W R ca cW law:PR k)(v:Fin k→M)
    (hg:VForm (eval g v))(hp:VForm (eval p v))(ha:VForm (eval A v))(hw:VForm (eval W v))(hr:VForm (eval R v))
    (hca:VProof (eval ca v) (eval A v))
    (hcW:VProof (eval cW v) (eval (mkImp g (mkImp p W)) v))
    (hl:VProof (eval law v) (eval (mkImp (mkAnd A W) R) v)):
    VProof (eval (quantifiedReceiptAssembly g p A W R ca cW law) v) (eval (mkImp g (mkImp p R)) v):=by
  let h:=mkAnd g p
  have hh:=andCodeValid g p v hg hp
  have hW:=ctxApplyNestedValid h g p W _ _ cW v hh hg hp hw
    (andLeftValid g p v hg hp) (andRightValid g p v hg hp) hcW
  exact curryValid g p R _ v hg hp hr
    (ctxLaw2Valid h A W R _ _ law v hh ha hw hr (weakenValid h A ca v hh ha hca) hW hl)
#print axioms quantifiedReceiptAssemblyValid
end PALogic.Spec.PA.Certificate.NumericalCheck.Model

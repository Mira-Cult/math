import OrdinalAnalysisAdaptersPAClockReflection436.AtomSourceExact
import OrdinalAnalysisAdaptersPAClockReflection436.MaskedFormulaGoal
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 8000000
set_option linter.unusedSimpArgs false
namespace PALogic.Spec.PA.NumericSyntax.SigmaReceipt.Model
open Aperture.PRA Aperture.PRA.Packed Aperture.Bridge Aperture.Code
open PALogic.Schematic.Numeric
open PALogic.Spec.PA.NumericSyntax PALogic.Spec.PA.NumericSyntax.Model
open PALogic.Spec.PA.Certificate.NumericalCheck.Model PALogic.Spec.PA.Certificate.NumericalCheck
open L2Logic.DirectGraph
open scoped Aperture.PRA.Packed
variable {M:Type} [Ops M] [Aperture.PRA.Model M] {k:Nat}

theorem atomCtorRead (l neg:Bool)(a b:PR k)(v:Fin k→M):
    eval (PR.comp (atomCtorPR l neg) (args2 a b)) v=atomRawM l neg (eval a v) (eval b v) := by
  cases l <;> cases neg <;> simp only [atomCtorPR,atomRaw,atomRawM,Bool.true_eq_false,Bool.false_eq_true,ite_false,ite_true,
    Equations.comp,pairE,constE,Equations.proj,args2,Fin.cases_zero,Fin.cases_succ] <;> rfl

def maskedAtomProof (terms:TermSourceData)(l neg:Bool)(ctor:GraphProofData (atomCtorPR l neg))
    (height:GraphProofData heightFlagPR)(bridge lawCert:Nat)(o e n a b:PR k):PR k:=
  atomProfileProof sourceProfile (PR.comp (atomCtorPR l neg) (args2 a b))
    terms l neg ctor height bridge lawCert o e n a b

theorem maskedAtomProofValid
    (terms:TermSourceData)(l neg:Bool)(ctor:GraphProofData (atomCtorPR l neg))
    (height:GraphProofData heightFlagPR)(bridge lawCert:Nat)(o e n a b:PR k)(v:Fin k→M)
    (hd:terms.Valid)(hb:terms.Bounded (eval o v))
    (hc:ctor.Valid)(hcb:ctor.Bounded (eval o v))(hh:height.Valid)(hhb:height.Bounded (eval o v))
    (hbridge:test checkedPR bridge (encodeFormula (atomGraphBridgeLaw l neg))=1)
    (hbridgeB:lit (formCode (atomGraphBridgeLaw l neg))<ₚeval o v)
    (hlaw:test checkedPR lawCert (encodeFormula (positionalLaw (atomDirectBody l neg)))=1)
    (hlawB:lit (formCode (positionalLaw (atomDirectBody l neg)))<ₚeval o v)
    (he:LowTerm o e v)(hn:eval n v≤ₚeval o v)
    (ha:at1 termHeightPR (eval a v)≠Z)(haN:eval a v<ₚeval n v)
    (hb':at1 termHeightPR (eval b v)≠Z)(hbN:eval b v<ₚeval n v):
    VProof (eval (maskedAtomProof terms l neg ctor height bridge lawCert o e n a b) v)
      (eval (maskedFormulaGoal o (PR.comp (atomCtorPR l neg) (args2 a b)) e n) v):=by
  let f:=PR.comp (atomCtorPR l neg) (args2 a b)
  have sa:SupportOk sourceProfile.maskPR (eval n v) (eval a v) (sourceProfile.liveData (eval f v)):=by
    change SupportOk sourceFreeMask (eval n v) (eval a v) (eval f v)
    rw [atomCtorRead];exact atomSupportLeft _ _ _ _ _
  have sb:SupportOk sourceProfile.maskPR (eval n v) (eval b v) (sourceProfile.liveData (eval f v)):=by
    change SupportOk sourceFreeMask (eval n v) (eval b v) (eval f v)
    rw [atomCtorRead];exact atomSupportRight _ _ _ _ _
  have h:=atomProfileProofValid sourceProfile f terms l neg ctor height bridge lawCert o e n a b v hd hb hc hcb hh hhb
    hbridge hbridgeB hlaw hlawB he hn ha haN hb' hbN sa sb
  have eq:=atomNativeExact l neg a b v ha hb'
  unfold maskedFormulaGoal
  simp only [mkImp,canonFE,imp,binModel,rawModel,eq] at h ⊢
  exact h
#print axioms maskedAtomProofValid
end PALogic.Spec.PA.NumericSyntax.SigmaReceipt.Model

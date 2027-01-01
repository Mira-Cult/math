import PASigmaReceiptModel436.ReceiptShape
import OrdinalAnalysisAdaptersPAClockReflection436.SyntaxReceiptConstructors
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 8000000
set_option linter.unusedSimpArgs false
namespace PALogic.Spec.PA.NumericSyntax.SigmaReceipt.Model
open Aperture.PRA Aperture.PRA.Packed Aperture.Bridge Aperture.Code
open scoped Aperture.PRA.Packed
variable {M:Type} [Ops M] [Aperture.PRA.Model M]
local notation "⟦" f "," n "⟧"=>at1 f n

/-- Change only the actual root truth-request bit. Syntax acceptance
requires accepted recursive child receipts, not that the children
have syntax mode. No recursive truth-to-syntax transformation is needed. -/
def syntaxRootPR:PR 1:=
  makeNode (tag I) .zero (form I) (env I) (payload I)

theorem syntaxRootRead (r:M):at1 syntaxRootPR r=nodeM ⟦tag I,r⟧ Z ⟦form I,r⟧ ⟦env I,r⟧ ⟦payload I,r⟧:=by
  unfold syntaxRootPR makeNode nodeM at1
  simp only [pairE,Equations.zero]

theorem syntaxRootAccepted (r:M)(hr:acceptedM r):acceptedM (at1 syntaxRootPR r) := by
  rw [syntaxRootRead]
  rcases acceptedShape r hr with ⟨l,n,t,u,htag,hpay,hf,ht,hu⟩|
    ⟨d,a,b,htag,hpay,hf,al,aa,bl,ba⟩|⟨x,v,a,htag,hpay,hf,al,aa⟩|
    ⟨x,b,a,rows,htag,hpay,hf,ht,fresh,al,aa⟩
  · rw [htag,hpay,hf];exact admitAtomSyntax l n t u _ ht hu
  · rw [htag,hpay,hf];exact admitBinSyntax d _ a b aa ba
  · rw [htag,hpay,hf];exact admitExSyntax x v _ a aa
  · rw [htag,hpay,hf];exact admitAllSyntax x b a _ rows ht fresh aa

theorem syntaxRootMode (r:M):⟦mode I,at1 syntaxRootPR r⟧=Z:=by rw [syntaxRootRead,nodeMode]
theorem syntaxRootForm (r:M):⟦form I,at1 syntaxRootPR r⟧=⟦form I,r⟧:=by rw [syntaxRootRead,nodeForm]
#print axioms syntaxRootAccepted
end PALogic.Spec.PA.NumericSyntax.SigmaReceipt.Model

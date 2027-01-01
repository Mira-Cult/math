import OrdinalAnalysisAdaptersPAClockReflection436.BinaryLawParity
import OrdinalAnalysisAdaptersPAClockReflection436.MaskedContextTransport
import OrdinalAnalysisAdaptersPAClockReflection436.SyntaxReceiptSource
import OrdinalAnalysisAdaptersPAClockReflection436.SourceBinaryLogic
import OrdinalAnalysisAdaptersPAClockReflection436.MaskedFormulaGoal
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 12000000
set_option maxRecDepth 10000
namespace PALogic.Spec.PA.NumericSyntax.SigmaReceipt.Model
open Aperture.PRA Aperture.PRA.Packed Aperture.Bridge Aperture.Code
open PALogic.Schematic.Numeric
open PALogic.Spec.PA.NumericSyntax PALogic.Spec.PA.NumericSyntax.Model
open PALogic.Spec.PA.Certificate.NumericalCheck.Model PALogic.Spec.PA.Certificate.NumericalCheck
open L2Logic.DirectGraph
open Aperture.Graded.ArrowFloor.Candidate Aperture.Graded.ArrowFloor.Model
open scoped Aperture.PRA.Packed
variable {M:Type} [Aperture.PRA.Ops M] [Aperture.PRA.Model M] {k:Nat}
attribute [local irreducible] graphTemplate directLawInstance maskedContext maskTransportProof mkImp

def binaryChildProof (o e n child parent cert:PR k):PR k :=
  impChainProof (maskedContext sourceFreeMask o e n parent) (maskedContext sourceFreeMask o e n child)
    (mkImp (canonF child) (rawWitnessCode true o child e))
    (maskTransportProof sourceFreeMask sourceFreeMask o e n parent child) cert

theorem binaryChildProofValid (o e n child parent cert:PR k)(v:Fin k→M)
    (he:VTerm (eval e v))(hf:VForm (eval (canonF child) v))
    (h:∀ i,i<ₚeval n v→at2 sourceFreeMask i (eval child v)≠Z→at2 sourceFreeMask i (eval parent v)≠Z)
    (hc:VProof (eval cert v) (eval (maskedFormulaGoal o child e n) v)):
    VProof (eval (binaryChildProof o e n child parent cert) v)
      (eval (mkImp (maskedContext sourceFreeMask o e n parent)
        (mkImp (canonF child) (rawWitnessCode true o child e))) v) :=
  impChainValid _ _ _ _ _ v
    (maskedContextValid _ _ _ _ _ _ he) (maskedContextValid _ _ _ _ _ _ he)
    (validImp _ _ _ hf (rawWitnessCodeValid _ _ _ _ _ he))
    (maskTransportProofValid _ _ _ _ _ _ _ _ he h) hc

/-- Binary source construction uses both original child derivations.
In a disjunction each branch uses a syntax-only witness for the unchosen
operand; nothing selects the true operand at compile time. -/
def maskedBinaryProof (d:Bool)(ctor:GraphProofData (binCtorPR d))
    (syntaxData:GraphProofData syntaxReceiptFlag)(syntaxCert:Nat)(laws:Bool→Nat)
    (o e n a b ra rb ca cb:PR k):PR k :=
  let f:=PR.comp (binCtorPR d) (args2 a b)
  let g:=maskedContext sourceFreeMask o e n f
  let p:=canonF a
  let q:=canonF b
  let A:=graphNumeral (binCtorPR d) o (args2 a b) f
  let B:=rawWitnessCode true o a e
  let C:=rawWitnessCode true o b e
  let R:=rawWitnessCode true o f e
  let cA:=ctor.compile k o (args2 a b)
  let cB:=binaryChildProof o e n a f ca
  let cC:=binaryChildProof o e n b f cb
  let law:=fun s=>directLawInstance (binaryDirectBody d s) (laws s) o
    (args4 (numeralAt a) (numeralAt b) e (numeralAt f))
  if d then
    disjoinedReceipt g p q A B C (rawWitnessCode false o a e) (rawWitnessCode false o b e) R
      cA cB cC (syntaxReceiptProof syntaxData syntaxCert o ra a)
      (syntaxReceiptProof syntaxData syntaxCert o rb b) (law true) (law false)
  else conjoinedReceipt g p q A B C R cA cB cC (law true)

theorem maskedBinaryProofValid (d:Bool)(ctor:GraphProofData (binCtorPR d))
    (syntaxData:GraphProofData syntaxReceiptFlag)(syntaxCert:Nat)(laws:Bool→Nat)
    (o e n a b ra rb ca cb:PR k)(v:Fin k→M)
    (hctor:ctor.Valid)(hctorB:ctor.Bounded (eval o v))
    (hs:syntaxData.Valid)(hsB:syntaxData.Bounded (eval o v))
    (hsc:test checkedPR syntaxCert (encodeFormula (positionalLaw syntaxFromReceiptBody))=1)
    (hscB:lit (formCode (positionalLaw syntaxFromReceiptBody))<ₚeval o v)
    (hl:∀ s,test checkedPR (laws s) (encodeFormula (positionalLaw (binaryDirectBody d s)))=1)
    (hlB:∀ s,lit (formCode (positionalLaw (binaryDirectBody d s)))<ₚeval o v)
    (he:LowTerm o e v)
    (ha:at1 formHeightPR (eval a v)≠Z)(hb:at1 formHeightPR (eval b v)≠Z)
    (hra:acceptedM (eval ra v))(hram:at1 (mode I) (eval ra v)=Z)(hraf:at1 (form I) (eval ra v)=eval a v)
    (hrb:acceptedM (eval rb v))(hrbm:at1 (mode I) (eval rb v)=Z)(hrbf:at1 (form I) (eval rb v)=eval b v)
    (hca:VProof (eval ca v) (eval (maskedFormulaGoal o a e n) v))
    (hcb:VProof (eval cb v) (eval (maskedFormulaGoal o b e n) v)):
    VProof (eval (maskedBinaryProof d ctor syntaxData syntaxCert laws o e n a b ra rb ca cb) v)
      (eval (maskedFormulaGoal o (PR.comp (binCtorPR d) (args2 a b)) e n) v) := by
  let f:=PR.comp (binCtorPR d) (args2 a b)
  let g:=maskedContext sourceFreeMask o e n f
  let p:=canonF a
  let q:=canonF b
  let A:=graphNumeral (binCtorPR d) o (args2 a b) f
  let B:=rawWitnessCode true o a e
  let C:=rawWitnessCode true o b e
  let R:=rawWitnessCode true o f e
  let cA:=ctor.compile k o (args2 a b)
  let cB:=binaryChildProof o e n a f ca
  let cC:=binaryChildProof o e n b f cb
  let law:=fun s=>directLawInstance (binaryDirectBody d s) (laws s) o
    (args4 (numeralAt a) (numeralAt b) e (numeralAt f))
  have hg:=maskedContextValid sourceFreeMask o e n f v he.1
  have hp:VForm (eval p v):=by unfold p;rw [canonFE];exact (canonFValid _).mpr ha
  have hq:VForm (eval q v):=by unfold q;rw [canonFE];exact (canonFValid _).mpr hb
  have hA:=graphNumeralValid (binCtorPR d) o (args2 a b) f v
  have hB:=rawWitnessCodeValid true o a e v he.1
  have hC:=rawWitnessCodeValid true o b e v he.1
  have hR:=rawWitnessCodeValid true o f e v he.1
  have pcA:VProof (eval cA v) (eval A v):=ctor.compileValid hctor k o (args2 a b) v hctorB
  have pcB:=binaryChildProofValid o e n a f ca v he.1 hp
    (fun i _ h=>by unfold f;rw [binCtorRead];exact binaryMaskLeft _ _ _ _ h) hca
  have pcC:=binaryChildProofValid o e n b f cb v he.1 hq
    (fun i _ h=>by unfold f;rw [binCtorRead];exact binaryMaskRight _ _ _ _ h) hcb
  have pl (s:Bool):VProof (eval (law s) v)
      (eval (mkImp (mkAnd A (mkAnd (rawWitnessCode (if d then s else true) o a e)
        (rawWitnessCode (if d then !s else true) o b e))) R) v):=by
    have hx:∀ i,LowTerm o (args4 (numeralAt a) (numeralAt b) e (numeralAt f) i) v:=by
      intro i;refine Fin.cases (lowNumeral _ _ _) (fun j=>Fin.cases (lowNumeral _ _ _) (fun z=>Fin.cases he (fun _=>lowNumeral _ _ _) z) j) i
    have h:=directLawInstanceValid (binaryDirectBody d s) (laws s) o _ v (hl s) (hlB s) hx
    rw [binaryReceiptLawParity] at h
    exact h
  have target:eval (mkImp g (mkImp (nativeBinary d p q) R)) v=
      eval (maskedFormulaGoal o f e n) v:=by
    unfold maskedFormulaGoal
    apply impCodeCongr v rfl
    apply impCodeCongr v
    · exact nativeBinaryExact d a b v ha hb
    · rfl
  rw [←target]
  cases d
  · exact conjoinedReceiptValid g p q A B C R cA cB cC (law true) v hg hp hq hA hB hC hR pcA pcB pcC (pl true)
  · have hsa:=syntaxReceiptProofValid syntaxData syntaxCert o ra a v hs hsB hsc hscB hra hram hraf
    have hsb:=syntaxReceiptProofValid syntaxData syntaxCert o rb b v hs hsB hsc hscB hrb hrbm hrbf
    rw [rawSyntaxEnvironmentIrrelevant o a mkZero e] at hsa
    rw [rawSyntaxEnvironmentIrrelevant o b mkZero e] at hsb
    exact disjoinedReceiptValid g p q A B C _ _ R cA cB cC _ _ (law true) (law false) v hg hp hq hA hB hC
      (rawWitnessCodeValid false o a e v he.1) (rawWitnessCodeValid false o b e v he.1) hR pcA pcB pcC hsa hsb (pl true) (pl false)
#print axioms maskedBinaryProofValid
end PALogic.Spec.PA.NumericSyntax.SigmaReceipt.Model

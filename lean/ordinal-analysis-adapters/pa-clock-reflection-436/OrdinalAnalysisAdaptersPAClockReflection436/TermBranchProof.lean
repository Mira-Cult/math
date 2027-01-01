import OrdinalAnalysisAdaptersPAClockReflection436.SourceAgreementRead
import OrdinalAnalysisAdaptersPAClockReflection436.TermLawParity
import OrdinalAnalysisAdaptersPAClockReflection436.PositionalTermLaw
import OrdinalAnalysisAdaptersPASchematic436.LowRawTerm
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 12000000
set_option linter.unusedSimpArgs false
namespace PALogic.Spec.PA.NumericSyntax.SigmaReceipt.Model
open Aperture.PRA Aperture.PRA.Packed Aperture.Bridge Aperture.Code
open PALogic.Schematic.Numeric PALogic.PRRepresentation
open PALogic.Spec.PA.NumericSyntax.Model
open PALogic.Spec.PA.Certificate.NumericalCheck.Model PALogic.Spec.PA.Certificate.NumericalCheck
open L2Logic.DirectGraph
open scoped Aperture.PRA.Packed
variable {M:Type} [Ops M] [Aperture.PRA.Model M] {k:Nat}
attribute [local irreducible] graphTemplate directLawInstance
/-- Variable constructor: the actual numerical code printer for a PA
proof of the term evaluation graph from the whole agreement context. -/
def varContextProof (d:GraphProofData varCtorPR)(cert:Nat)(o e g i lookup:PR k):PR k:=
  let t:=PR.comp varCtorPR (fun _=>i)
  let p:=graphValueCode varCtorPR o (fun _=>i)
  let q:=lookupGraph o i e (mkVar i)
  let r:=termGraph o t e (mkVar i)
  let law:=directLawInstance varDirectBody cert o (args4 (numeralAt i) e (mkVar i) (numeralAt t))
  ctxLaw2 g p q r (weakenCode g p (d.compile k o (fun _=>i))) lookup law

theorem varContextProofValid (d:GraphProofData varCtorPR)(cert:Nat)(o e g i lookup:PR k)(v:Fin k→M)
    (hd:d.Valid)(hb:d.Bounded (eval o v))
    (hc:test checkedPR cert (encodeFormula (positionalLaw varDirectBody))=1)
    (hbound:lit (formCode (positionalLaw varDirectBody))<ₚeval o v)
    (he:LowTerm o e v)(hi:eval i v≤ₚeval o v)(hg:VForm (eval g v))
    (hQ:VProof (eval lookup v) (eval (mkImp g (lookupGraph o i e (mkVar i))) v)):
    VProof (eval (varContextProof d cert o e g i lookup) v)
      (eval (mkImp g (termGraph o (PR.comp varCtorPR (fun _=>i)) e (mkVar i))) v):=by
  let t:=PR.comp varCtorPR (fun _=>i)
  let p:=graphValueCode varCtorPR o (fun _=>i)
  let q:=lookupGraph o i e (mkVar i)
  let r:=termGraph o t e (mkVar i)
  let xs:=args4 (numeralAt i) e (mkVar i) (numeralAt t)
  let law:=directLawInstance varDirectBody cert o xs
  have hp:VForm (eval p v):=graphNumeralValid _ _ _ _ _
  have hq:=lookupGraphValid o i e (mkVar i) v he.1 (validVar _ _)
  have hr:=termGraphValid o t e (mkVar i) v he.1 (validVar _ _)
  have hx:∀ j,LowTerm o (xs j) v:=by
    intro j
    refine Fin.cases ?_ (fun l=>Fin.cases ?_ (fun q=>Fin.cases ?_ (fun _=>?_ ) q) l) j
    · exact lowNumeral _ _ _
    · exact he
    · exact lowVar o i v hi
    · exact lowNumeral _ _ _
  have hl:=directLawInstanceValid varDirectBody cert o xs v hc hbound hx
  have hl':VProof (eval law v) (eval (mkImp (mkAnd p q) r) v):=by
    unfold xs at hl
    rw [varLawParity] at hl
    exact hl
  have hP:=weakenValid _ _ _ v hg hp (d.compileValid hd k o (fun _=>i) v hb)
  exact ctxLaw2Valid g p q r _ _ law v hg hp hq hr hP hQ hl'

/-- Zero constructor: a real checked source proof, with the numerical
code constructor graph and an actual static PA source law. -/
def zeroContextProof (d:GraphProofData zeroCtorPR)(cert:Nat)(o e g:PR k):PR k:=
  let t:PR k:=PR.comp zeroCtorPR (fun _=>.zero)
  let p:=graphValueCode zeroCtorPR o (fun _=>.zero)
  let r:=termGraph o t e mkZero
  let law:=directLawInstance zeroDirectBody cert o (args2 e (numeralAt t))
  ctxLaw1 g p r (weakenCode g p (d.compile k o (fun _=>.zero))) law

theorem zeroContextProofValid (d:GraphProofData zeroCtorPR)(cert:Nat)(o e g:PR k)(v:Fin k→M)
    (hd:d.Valid)(hb:d.Bounded (eval o v))
    (hc:test checkedPR cert (encodeFormula (positionalLaw zeroDirectBody))=1)
    (hbound:lit (formCode (positionalLaw zeroDirectBody))<ₚeval o v)
    (he:LowTerm o e v)(hg:VForm (eval g v)):
    VProof (eval (zeroContextProof d cert o e g) v)
      (eval (mkImp g (termGraph o (PR.comp zeroCtorPR (fun _=>.zero)) e mkZero)) v):=by
  let t:PR k:=PR.comp zeroCtorPR (fun _=>.zero)
  let p:=graphValueCode zeroCtorPR o (fun _=>.zero)
  let r:=termGraph o t e mkZero
  let xs:=args2 e (numeralAt t)
  let law:=directLawInstance zeroDirectBody cert o xs
  have hp:VForm (eval p v):=graphNumeralValid _ _ _ _ _
  have hr:=termGraphValid o t e mkZero v he.1 (validZero _)
  have hx:∀ j,LowTerm o (xs j) v:=by
    intro j;refine Fin.cases he (fun _=>lowNumeral _ _ _) j
  have hl:=directLawInstanceValid zeroDirectBody cert o xs v hc hbound hx
  unfold xs at hl
  rw [zeroLawParity] at hl
  have eq:eval (graphTemplate zeroCtorPR o (fun _=>mkZero) (numeralAt t)) v=eval p v:=by
    unfold p graphValueCode graphNumeral
    apply graphTemplateCongr _ _ _ _ _ _ _ _ (fun _=>validZero _) (fun _=>numeralAtValid _ _) (numeralAtValid _ _) (numeralAtValid _ _)
    · intro
      apply canonicalTermEq (validZero _) (numeralAtValid _ _)
      rw [rawZero,numeralAtRaw,Equations.zero]
      exact numeralRawZero.symm
    · rfl
    · rfl
  have hform:=impCodeCongr v eq (rfl:eval r v=eval r v)
  rw [hform] at hl
  have hP:=weakenValid _ _ _ v hg hp (d.compileValid hd k o (fun _=>.zero) v hb)
  exact ctxLaw1Valid g p r _ law v hg hp hr hP hl
def varSourceProof (d:GraphProofData varCtorPR)(cert:Nat)(o e n i:PR k):PR k:=
  varContextProof d cert o e (agreementContext o e n) i (agreementProjection o e n i)

theorem varSourceProofValid (d:GraphProofData varCtorPR)(cert:Nat)(o e n i:PR k)(v:Fin k→M)
    (hd:d.Valid)(hb:d.Bounded (eval o v))
    (hc:test checkedPR cert (encodeFormula (positionalLaw varDirectBody))=1)
    (hbound:lit (formCode (positionalLaw varDirectBody))<ₚeval o v)
    (he:LowTerm o e v)(hi:eval i v<ₚeval n v)(ho:eval n v≤ₚeval o v):
    VProof (eval (varSourceProof d cert o e n i) v)
      (eval (mkImp (agreementContext o e n) (termGraph o (PR.comp varCtorPR (fun _=>i)) e (mkVar i))) v):=by
  exact varContextProofValid d cert o e _ i _ v hd hb hc hbound he
    (leTrans (leTrans (leStep _) hi) ho) (agreementContextValid o e n v he.1)
    (agreementProjectionValid o e n i v he.1 hi)

def zeroSourceProof (d:GraphProofData zeroCtorPR)(cert:Nat)(o e n:PR k):PR k:=
  zeroContextProof d cert o e (agreementContext o e n)

theorem zeroSourceProofValid (d:GraphProofData zeroCtorPR)(cert:Nat)(o e n:PR k)(v:Fin k→M)
    (hd:d.Valid)(hb:d.Bounded (eval o v))
    (hc:test checkedPR cert (encodeFormula (positionalLaw zeroDirectBody))=1)
    (hbound:lit (formCode (positionalLaw zeroDirectBody))<ₚeval o v)
    (he:LowTerm o e v):
    VProof (eval (zeroSourceProof d cert o e n) v)
      (eval (mkImp (agreementContext o e n) (termGraph o (PR.comp zeroCtorPR (fun _=>.zero)) e mkZero)) v):=by
  exact zeroContextProofValid d cert o e _ v hd hb hc hbound he (agreementContextValid o e n v he.1)
#print axioms varSourceProofValid
#print axioms zeroSourceProofValid
end PALogic.Spec.PA.NumericSyntax.SigmaReceipt.Model

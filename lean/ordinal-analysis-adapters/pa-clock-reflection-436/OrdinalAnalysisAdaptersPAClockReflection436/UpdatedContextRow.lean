import OrdinalAnalysisAdaptersPAClockReflection436.UpdateLawParity
import OrdinalAnalysisAdaptersPAClockReflection436.MaskedAgreement
import OrdinalAnalysisAdaptersPAModel436.RosterSynthesis
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 16000000
set_option maxRecDepth 10000
namespace PALogic.Spec.PA.NumericSyntax.SigmaReceipt.Model
open Aperture.PRA Aperture.PRA.Packed Aperture.PRA.Packed.Course Aperture.Bridge Aperture.Code
open PALogic.Schematic.Numeric
open PALogic.Spec.PA.NumericSyntax PALogic.Spec.PA.NumericSyntax.Model
open PALogic.Spec.PA.Certificate.NumericalCheck.Model PALogic.Spec.PA.Certificate.NumericalCheck
open L2Logic.DirectGraph
open scoped Aperture.PRA.Packed
variable {M:Type} [Ops M] [Aperture.PRA.Model M] {k:Nat}
attribute [local irreducible] graphTemplate mkImp directLawInstance maskedContext maskedProjection

structure UpdateSourceData where
  difference:GraphProofData differentPR
  hit:Nat
  miss:Nat

def UpdateSourceData.Valid (d:UpdateSourceData):Prop:=
  d.difference.Valid ∧ test checkedPR d.hit (encodeFormula (positionalLaw updateHitDirectBody))=1 ∧
  test checkedPR d.miss (encodeFormula (positionalLaw updateMissFlagBody))=1

def UpdateSourceData.Bounded (d:UpdateSourceData)(o:M):Prop:=
  d.difference.Bounded o ∧ lit (formCode (positionalLaw updateHitDirectBody))<ₚo ∧
  lit (formCode (positionalLaw updateMissFlagBody))<ₚo

def updateContext (mask:PR 2)(o n f x e e':PR k):PR k :=
  mkAnd (maskedContext mask o e n f) (updateGraph o x (mkVar x) e e')

/-- One row of the child agreement roster under an actual source environment
update. The hit row uses the update law; the miss row uses the parent's
actual retained row, plus the verified arithmetic disequality graph. -/
def updatedLookupProof (d:UpdateSourceData)(mask:PR 2)(o n f x e e' i:PR k):PR k :=
  let g:=maskedContext mask o e n f
  let U:=updateGraph o x (mkVar x) e e'
  let h:=mkAnd g U
  let R:=lookupGraph o i e' (mkVar i)
  let old:=lookupGraph o i e (mkVar i)
  let diff:=differenceFormula o i x
  let hit:=directLawInstance updateHitDirectBody d.hit o (args4 (numeralAt x) (mkVar x) e e')
  let miss:=directLawInstance updateMissFlagBody d.miss o (args6 (numeralAt i) (numeralAt x) (mkVar x) e e' (mkVar i))
  eqIf i x (ctxLaw1 h U R (andRightProof g U) hit)
    (ctxThreeLaw h diff U old R (d.difference.compile k o (args2 i x))
      (andRightProof g U) (impChainProof h g old (andLeftProof g U) (maskedProjection mask o e n f i)) miss)

theorem lookupIndexCongr (o i x e:PR k)(v:Fin k→M)(he:VTerm (eval e v))(h:eval i v=eval x v):
    eval (lookupGraph o i e (mkVar i)) v=eval (lookupGraph o x e (mkVar x)) v:=by
  unfold lookupGraph
  apply graphTemplateCongr _ _ _ _ _ _ _ _ (fun j=>Fin.cases (numeralAtValid _ _) (fun _=>he) j)
    (fun j=>Fin.cases (numeralAtValid _ _) (fun _=>he) j) (validVar _ _) (validVar _ _)
  · intro j;refine Fin.cases ?_ (fun _=>rfl) j;simp only [Fin.cases_zero,numeralAt,oneE,h]
  · simp only [mkVar,canonTE,var,taggedModel,h]
  · rfl

theorem updatedLookupProofValid (d:UpdateSourceData)(mask:PR 2)(o n f x e e' i:PR k)(v:Fin k→M)
    (hd:d.Valid)(hb:d.Bounded (eval o v))
    (he:LowTerm o e v)(he':LowTerm o e' v)
    (hi:eval i v<ₚeval n v)(hn:eval n v≤ₚeval o v)(hx:eval x v≤ₚeval o v)
    (hm:eval i v≠eval x v→at2 mask (eval i v) (eval f v)≠Z):
    VProof (eval (updatedLookupProof d mask o n f x e e' i) v)
      (eval (mkImp (updateContext mask o n f x e e') (lookupGraph o i e' (mkVar i))) v):=by
  let g:=maskedContext mask o e n f
  let U:=updateGraph o x (mkVar x) e e'
  let h:=mkAnd g U
  let R:=lookupGraph o i e' (mkVar i)
  let old:=lookupGraph o i e (mkVar i)
  let diff:=differenceFormula o i x
  have hg:=maskedContextValid mask o e n f v he.1
  have hU:=updateGraphValid o x (mkVar x) e e' v (validVar _ _) he.1 he'.1
  have hh:=andCodeValid g U v hg hU
  have hR:=lookupGraphValid o i e' (mkVar i) v he'.1 (validVar _ _)
  have hold:=lookupGraphValid o i e (mkVar i) v he.1 (validVar _ _)
  have hright:=andRightValid g U v hg hU
  have hleft:=andLeftValid g U v hg hU
  have hiO:eval i v≤ₚeval o v:=leTrans (leTrans (leStep _) hi) hn
  unfold updatedLookupProof
  rw [eqIfE']
  by_cases eq:eval i v=eval x v
  · rw [ite_eq_left eq]
    have hxargs:∀j,LowTerm o (args4 (numeralAt x) (mkVar x) e e' j) v:=by
      intro j;refine Fin.cases (lowNumeral _ _ _) (fun a=>Fin.cases (lowVar _ _ _ hx) (fun b=>Fin.cases he (fun _=>he') b) a) j
    have law:=directLawInstanceValid updateHitDirectBody d.hit o _ v hd.2.1 hb.2.1 hxargs
    rw [updateHitLawParity] at law
    have hr:=lookupIndexCongr o i x e' v he'.1 eq
    have law':VProof (eval (directLawInstance updateHitDirectBody d.hit o (args4 (numeralAt x) (mkVar x) e e')) v)
      (eval (mkImp U R) v):=by
      rw [impCodeCongr v rfl hr];exact law
    exact ctxLaw1Valid _ _ _ _ _ v hh hU hR hright law'
  · rw [ite_eq_right eq]
    have hxargs:∀j,LowTerm o (args6 (numeralAt i) (numeralAt x) (mkVar x) e e' (mkVar i) j) v:=by
      intro j;refine Fin.cases (lowNumeral _ _ _) (fun a=>Fin.cases (lowNumeral _ _ _)
        (fun b=>Fin.cases (lowVar _ _ _ hx) (fun c=>Fin.cases he (fun z=>Fin.cases he' (fun _=>lowVar _ _ _ hiO) z) c) b) a) j
    have law:=directLawInstanceValid updateMissFlagBody d.miss o _ v hd.2.2 hb.2.2 hxargs
    rw [updateMissLawParity] at law
    have hp:=maskedProjectionValid mask o e n f i v he.1 hi (hm eq)
    have hhOld:=impChainValid h g old _ _ v hh hg hold hleft hp
    exact ctxThreeLawValid h diff U old R _ _ _ _ v hh (differenceFormulaValid o i x v) hU hold hR
      (differenceProofValid d.difference o i x v hd.1 hb.1 eq) hright hhOld law
#print axioms updatedLookupProofValid
end PALogic.Spec.PA.NumericSyntax.SigmaReceipt.Model

import OrdinalAnalysisAdaptersPAClockReflection436.ReflectedFamilyData
import OrdinalAnalysisAdaptersPAClockReflection436.FamilySourceLogic
import OrdinalAnalysisAdaptersPAClockReflection436.SourceSentenceModel
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 22000000
set_option maxRecDepth 12000
set_option linter.unusedSimpArgs false
namespace PALogic.Spec.PA.NumericSyntax.SigmaReceipt.Model
open Aperture.PRA Aperture.PRA.Packed Aperture.Bridge Aperture.Code
open PALogic.Schematic.Numeric
open PALogic.Spec.PA.NumericSyntax.Model
open PALogic.Spec.PA.NumericSyntax (formHeightPR formValidPR freePR varPR freeOnlyPR sentencePR)
open PALogic.Spec.PA.Certificate.NumericalCheck.Model PALogic.Spec.PA.Certificate.NumericalCheck
open L2Logic.DirectGraph
open scoped Aperture.PRA.Packed
variable {M:Type} [Ops M] [Aperture.PRA.Model M] {k:Nat}
attribute [local irreducible] graphTemplate mkImp directLawInstance maskedContext

/-- The complete actual source proof-code transformation up to the final
canonical-to-original alpha transport. The source input is the real
accepted ∀0∃1 PA proof; the output is the normalized receiptFamily. -/
def reflectedFamilyProof (d:FamilySourceData)(o n a y f r c:PR k):PR k:=
  let rawf:=one second f
  let e:=mkVar a
  let g:=maskedContext sourceFreeMask o e n rawf
  let U:=packGraph o e
  let p:=canonF rawf
  let B:=rawWitnessCode true o rawf e
  let S:=secondFormula o f
  let E:=template o familyEnv (familyEnvArgs f)
  let Q:=template o familyRaw (familyRawArgs f)
  let W:=template o familyWitness (familyWArgs f)
  let J:=template o familyAll (familyArgs f)
  let V:=familyValidFlag o f
  let Y:=normalizedFamily o f
  let child:=formulaCourseProof d.formulaData o n a y r
  let packCtx:=initialPackContextProof d.pack o e n rawf
  let total:=packTotalProof d.pack o a
  let iEnv:=directExIntro familyInner o e (familyEnvArgs f)
  let cS:=d.secondData.compile k o (fun _=>f)
  let intro:=familyEnvIntro S U B E cS iEnv
  let bodyEnv:=familyBodyToEnv a U g p B E packCtx child intro total
  let iRaw:=directExIntro familyEnv o (numeralAt rawf) (familyRawArgs f)
  let bodyRaw:=impChainProof p E Q bodyEnv iRaw
  let iW:=directExIntro familyRaw o (mkVar (constant 1)) (familyWArgs f)
  let bodyW:=impChainProof p Q W bodyRaw iW
  let nativeEx:=mkEx (constant 1) p
  let elim:=exElimCode (constant 1) p W bodyW
  let inst:=allElimProof .zero (mkVar .zero) nativeEx
  let cEx:=mpProof (one sentencePR f) nativeEx inst c
  let cW:=mpProof nativeEx W elim cEx
  let cLow:=genProof .zero W cW
  let ren:=directBinderRename familyWitness o (childBinder o familyWitness) .zero (familyArgs f)
  let cJ:=mpProof (mkAll .zero W) J ren cLow
  let cV:=d.validData.compile k o (fun _=>f)
  let law:=directLawInstance familyDirectBody d.law o (familyArgs f)
  mpProof (mkAnd V J) Y law (mpProof J (mkAnd V J) (mpProof V (mkImp J (mkAnd V J)) (andIntroProof V J) cV) cJ)

theorem reflectedFamilyProofValid (d:FamilySourceData)(o n a y f r c:PR k)(v:Fin k→M)
    (hd:d.Valid)(hb:d.Bounded (eval o v))
    (hn:eval n v≤ₚeval o v)(ha:eval a v≤ₚeval o v)(hy:eval y v≤ₚeval o v)
    (hna:eval n v≤ₚeval a v)(hny:eval n v≤ₚeval y v)(hay:eval y v≠eval a v)
    (h2:lit 2≤ₚeval n v)
    (hf:VForm (eval f v))(hfree:at1 freeOnlyPR (Aperture.PRA.Packed.G (eval f v))=O)
    (hr:acceptedM (eval r v))(hrf:at1 (form I) (eval r v)=Aperture.PRA.Packed.G (eval f v))
    (hsize:Aperture.PRA.Packed.G (eval f v)<ₚeval n v)
    (hc:VProof (eval c v) (eval (one sentencePR f) v)):
    VProof (eval (reflectedFamilyProof d o n a y f r c) v) (eval (normalizedFamily o f) v):=by
  let rawf:=one second f
  let e:=mkVar a
  let g:=maskedContext sourceFreeMask o e n rawf
  let U:=packGraph o e
  let p:=canonF rawf
  let B:=rawWitnessCode true o rawf e
  let S:=secondFormula o f
  let E:=template o familyEnv (familyEnvArgs f)
  let Q:=template o familyRaw (familyRawArgs f)
  let W:=template o familyWitness (familyWArgs f)
  let J:=template o familyAll (familyArgs f)
  let V:=familyValidFlag o f
  let Y:=normalizedFamily o f
  let child:=formulaCourseProof d.formulaData o n a y r
  let packCtx:=initialPackContextProof d.pack o e n rawf
  let total:=packTotalProof d.pack o a
  let iEnv:=directExIntro familyInner o e (familyEnvArgs f)
  let cS:=d.secondData.compile k o (fun _=>f)
  let intro:=familyEnvIntro S U B E cS iEnv
  let bodyEnv:=familyBodyToEnv a U g p B E packCtx child intro total
  let iRaw:=directExIntro familyEnv o (numeralAt rawf) (familyRawArgs f)
  let bodyRaw:=impChainProof p E Q bodyEnv iRaw
  let iW:=directExIntro familyRaw o (mkVar (constant 1)) (familyWArgs f)
  let bodyW:=impChainProof p Q W bodyRaw iW
  let nativeEx:=mkEx (constant 1) p
  let elim:=exElimCode (constant 1) p W bodyW
  let inst:=allElimProof .zero (mkVar .zero) nativeEx
  let cEx:=mpProof (one sentencePR f) nativeEx inst c
  let cW:=mpProof nativeEx W elim cEx
  let cLow:=genProof .zero W cW
  let ren:=directBinderRename familyWitness o (childBinder o familyWitness) .zero (familyArgs f)
  let cJ:=mpProof (mkAll .zero W) J ren cLow
  let cV:=d.validData.compile k o (fun _=>f)
  let law:=directLawInstance familyDirectBody d.law o (familyArgs f)
  have hr':eval rawf v=Aperture.PRA.Packed.G (eval f v):=by unfold rawf;rw [oneE,gE]
  have hraw:at1 formHeightPR (eval rawf v)≠Z:=hr'.symm ▸ ((vFormIff _).mp hf).2
  have hR:eval rawf v<ₚeval a v:=by rw [hr'];exact leTrans hsize hna
  have hp:VForm (eval p v):=by unfold p;rw [canonFE];exact (canonFValid _).mpr hraw
  have he:=lowVar o a v ha
  have oneO:O≤ₚeval o v:=leTrans (leStep O) (leTrans h2 hn)
  have zeroA:eval a v≠Z:=by intro eq;have hh:=leTrans h2 hna;rw [eq] at hh;exact noSuccZ _ hh
  have oneA:eval a v≠O:=by intro eq;have hh:=leTrans h2 hna;rw [eq] at hh;exact notLT _ hh
  have hArg:∀j,LowTerm o (familyArgs f j) v:=fun _=>lowNumeral _ _ _
  have hWArg:∀j,LowTerm o (familyWArgs f j) v:=fun j=>Fin.cases (lowVar _ _ _ (by rw [Equations.zero];exact leZ _)) hArg j
  have hRawArg:∀j,LowTerm o (familyRawArgs f j) v:=fun j=>Fin.cases (lowVar _ _ _ (by rw [constE];exact oneO)) hWArg j
  have hEnvArg:∀j,LowTerm o (familyEnvArgs f j) v:=fun j=>Fin.cases (lowNumeral _ _ _) hRawArg j
  have hg:=maskedContextValid sourceFreeMask o e n rawf v he.1
  have hU:=packGraphValid o e v he.1
  have hB:=rawWitnessCodeValid true o rawf e v he.1
  have hS:=graphNumeralValid second o (fun _=>f) rawf v
  have hE:=templateValid familyEnv o _ v (fun j=>(hEnvArg j).1)
  have hQ:=templateValid familyRaw o _ v (fun j=>(hRawArg j).1)
  have hW:=templateValid familyWitness o _ v (fun j=>(hWArg j).1)
  have hJ:=templateValid familyAll o _ v (fun j=>(hArg j).1)
  have hV:=familyValidFlagValid o f v
  have hY:=templateValid (ofRelation receiptFamily) o _ v (fun j=>(hArg j).1)
  have hchild:=formulaCourseProofValid d.formulaData o n a y r v hd.1 hb.1 hn ha hy hna hny hay hr (hrf.symm ▸ hsize)
  have eq:eval (maskedFormulaGoal o (formAt r) e n) v=eval (maskedFormulaGoal o rawf e n) v:=
    maskedFormulaGoalCross _ _ _ _ _ _ _ _ _ _ rfl (by rw [formAtRead,hrf,hr']) rfl rfl he.1
  rw [eq] at hchild
  have hpCtx:=initialPackContextProofValid d.pack o e n rawf v hd.2.1 hb.2.1 he oneO hraw (hr'.symm ▸ hfree)
  have hpTotal:=packTotalProofValid d.pack o a v hd.2.1 hb.2.1 ha oneO zeroA oneA
  have hIntroEnv:=directExIntroValid familyInner o e _ v he hEnvArg
  rw [familyInnerParity] at hIntroEnv
  have hcS:VProof (eval cS v) (eval S v):=d.secondData.compileValid hd.2.2.1 k o (fun _=>f) v hb.2.2.1
  have hIntro:=familyEnvIntroValid S U B E cS iEnv v hS hU hB hE hcS hIntroEnv
  have hpa:at2 freePR (Aperture.PRA.Packed.G (eval p v)) (eval a v)=Z:=by unfold p;rw [canonFE,sndPair];exact formFreeAbove _ _ hR hraw
  have hfreeArgs:∀j,at2 varPR (Aperture.PRA.Packed.G (eval (familyEnvArgs f j) v)) (eval a v)=Z:=
    fun j=>Fin.cases (numeralAbsent rawf a v) (fun q=>Fin.cases (varDifferentAbsent (constant 1) a v (by rw [constE];exact oneA))
      (fun z=>Fin.cases (varDifferentAbsent .zero a v (by rw [Equations.zero];exact zeroA)) (fun _=>numeralAbsent f a v) z) q) j
  have hEa:=directTemplateAbsent familyEnv o _ v _ (fun j=>(hEnvArg j).1) hfreeArgs
  have hBodyEnv:=familyBodyToEnvValid a U g p B E packCtx child intro total v hU hg hp hB hE hpa hEa hpCtx hchild hIntro hpTotal
  have hIRaw:=directExIntroValid familyEnv o (numeralAt rawf) _ v (lowNumeral _ _ _) hRawArg
  have hBodyRaw:=impChainValid p E Q bodyEnv iRaw v hp hE hQ hBodyEnv hIRaw
  have hIW:=directExIntroValid familyRaw o (mkVar (constant 1)) _ v (lowVar _ _ _ (by rw [constE];exact oneO)) hWArg
  have hBodyW:=impChainValid p Q W bodyRaw iW v hp hQ hW hBodyRaw hIW
  have hWfree:∀j,at2 varPR (Aperture.PRA.Packed.G (eval (familyWArgs f j) v)) (eval (constant 1:PR k) v)=Z:=
    fun j=>Fin.cases (varDifferentAbsent .zero (constant 1) v (by rw [constE,Equations.zero];exact Equations.nz _)) (fun _=>numeralAbsent f (constant 1) v) j
  have hW1:=directTemplateAbsent familyWitness o _ v _ (fun j=>(hWArg j).1) hWfree
  have helim:=exElimCodeExact (constant 1) p W bodyW v hp hW hW1 hBodyW
  have hEx:=validEx (constant 1) p v hp
  have hinst:=nativeAllSelfValid (.zero:PR k) nativeEx v hEx
  have es:eval (mkAll .zero nativeEx) v=eval (one sentencePR f) v:=(nativeSourceSentence f v).symm
  rw [impCodeCongr v es (rfl:eval nativeEx v=eval nativeEx v)] at hinst
  have hCEx:=mpProofValid _ _ _ _ v hinst hc hEx
  have hCW:=mpProofValid _ _ _ _ v helim hCEx hW
  have hlow:=genProofValid (.zero:PR k) W cW v hCW
  have hren:=directAllFromLowValid familyWitness o (.zero:PR k) _ v hArg
    (by rw [Equations.zero];exact leZ _) (fun _=>numeralAbsent f .zero v)
  have hCJ:=mpProofValid _ _ _ _ v hren hlow hJ
  have hCV:=familyValidProofValid d.validData o f v hd.2.2.2.1 hb.2.2.2.1 hf
  have hLaw:=directLawInstanceValid familyDirectBody d.law o _ v hd.2.2.2.2 hb.2.2.2.2 hArg
  rw [familyLawCode] at hLaw
  have hVJ:=mpProofValid _ _ _ _ v (andIntroValid V J v hV hJ) hCV (validImp _ _ v hJ (validNeg _ _ (validImp _ _ _ hV (validNeg _ _ hJ))))
  have hBoth:=mpProofValid _ _ _ _ v hVJ hCJ (validNeg _ _ (validImp _ _ _ hV (validNeg _ _ hJ)))
  exact mpProofValid _ _ _ _ v hLaw hBoth hY
#print axioms reflectedFamilyProofValid
end PALogic.Spec.PA.NumericSyntax.SigmaReceipt.Model

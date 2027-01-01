import OrdinalAnalysisAdaptersPAClockReflection436.FormulaCourseValidity
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 12000000
namespace PALogic.Spec.PA.NumericSyntax.SigmaReceipt.Model
open Aperture.PRA Aperture.PRA.Packed Aperture.Bridge Aperture.Code
open PALogic.Schematic.Numeric
open PALogic.Spec.PA.NumericSyntax.Model
open PALogic.Spec.PA.NumericSyntax (varPR)
open PALogic.Spec.PA.Certificate.NumericalCheck
open L2Logic.DirectGraph
open scoped Aperture.PRA.Packed
variable {M:Type} [Ops M] [Aperture.PRA.Model M]

/-- Existence of a finite static roster of actual accepted source-law
certificates. Selection is outside the executable course; the selected
finite numerical certificates are constants in the PR program. -/
theorem formulaSourceDataExists:∃ d:FormulaSourceData,d.Valid:=by
  classical
  obtain ⟨diff,hDiff⟩:=graphProofDataExists differentPR
  obtain ⟨hit,hHit⟩:=fixedLawCertificateExists _ updateHitPositionalDerives
  obtain ⟨miss,hMiss⟩:=fixedLawCertificateExists _ updateMissFlagPositionalDerives
  obtain ⟨ac,hAc⟩:=graphProofDataExists allCtorPR
  obtain ⟨ht,hHt⟩:=graphProofDataExists heightFlagPR
  obtain ⟨fr,hFr⟩:=graphProofDataExists varPR
  obtain ⟨syn,hSyn⟩:=graphProofDataExists syntaxReceiptFlag
  obtain ⟨terms,hTerms⟩:=sourceTermDataExists
  obtain ⟨total,hTotal⟩:=fixedLawCertificateExists _ updateTotalPositionalDerives
  obtain ⟨back,hBack⟩:=fixedLawCertificateExists _ ltGraphBackDerives
  obtain ⟨sc,hSc⟩:=fixedLawCertificateExists _ syntaxFromReceiptDerives
  have allPos:PALogic.Spec.PA.Derives (positionalLaw allDirectBody):=
    positionalFromClosed _ (fun _ _ _ B ind=>allDirectValid B ind)
  obtain ⟨al,hAl⟩:=fixedLawCertificateExists _ allPos
  obtain ⟨ec,hEc⟩:=graphProofDataExists exCtorPR
  have exPos:PALogic.Spec.PA.Derives (positionalLaw exDirectBody):=
    positionalFromClosed _ (fun _ _ _ B ind=>exDirectValid B ind)
  obtain ⟨el,hEl⟩:=fixedLawCertificateExists _ exPos
  let upd:UpdateSourceData:=⟨diff,hit,miss⟩
  let all:AllSourceData:=⟨upd,ac,ht,fr,syn,terms,total,back,sc,al⟩
  let atomCtor:=fun l s=>Classical.choose (graphProofDataExists (atomCtorPR l s))
  let atomBridge:=fun l s=>Classical.choose (fixedLawCertificateExists _ (atomGraphBridgeDerives l s))
  let atomLaw:=fun l s=>Classical.choose (fixedLawCertificateExists _ (atomPositionalDerives l s))
  let binCtor:=fun d=>Classical.choose (graphProofDataExists (binCtorPR d))
  let binLaw:=fun d s=>Classical.choose (fixedLawCertificateExists _ (binaryPositionalLawDerives d s))
  refine ⟨⟨all,ec,el,atomCtor,atomBridge,atomLaw,binCtor,binLaw⟩,?_⟩
  refine ⟨⟨⟨hDiff,hHit,hMiss⟩,hAc,hHt,hFr,hSyn,hTerms,hTotal,hBack,hSc,hAl⟩,
    ⟨⟨hDiff,hHit,hMiss⟩,hEc,hTotal,hEl⟩,?_,?_⟩
  · intro l s
    exact ⟨Classical.choose_spec (graphProofDataExists (atomCtorPR l s)),
      Classical.choose_spec (fixedLawCertificateExists _ (atomGraphBridgeDerives l s)),
      Classical.choose_spec (fixedLawCertificateExists _ (atomPositionalDerives l s))⟩
  · intro b
    exact ⟨Classical.choose_spec (graphProofDataExists (binCtorPR b)),
      fun s=>Classical.choose_spec (fixedLawCertificateExists _ (binaryPositionalLawDerives b s))⟩

def atomLimits (d:FormulaSourceData)(l s:Bool):List Nat:=
  [formCode (atomGraphBridgeLaw l s),formCode (positionalLaw (atomDirectBody l s))]++(d.atomCtor l s).laws
def binLimits (d:FormulaSourceData)(b:Bool):List Nat:=
  [formCode (positionalLaw (binaryDirectBody b false)),formCode (positionalLaw (binaryDirectBody b true))]++(d.binaryCtor b).laws

def FormulaSourceData.limits (d:FormulaSourceData):List Nat:=
  [formCode (positionalLaw updateHitDirectBody),formCode (positionalLaw updateMissFlagBody),
   formCode (positionalLaw updateTotalBody),formCode ltGraphBackLaw,formCode (positionalLaw syntaxFromReceiptBody),
   formCode (positionalLaw allDirectBody),formCode (positionalLaw exDirectBody)] ++
  d.allData.update.difference.laws ++ d.allData.ctor.laws ++ d.allData.height.laws ++ d.allData.fresh.laws ++
  d.allData.syntaxData.laws ++ d.allData.terms.limits ++ d.exCtor.laws ++
  atomLimits d false false ++ atomLimits d false true ++ atomLimits d true false ++ atomLimits d true true ++
  binLimits d false ++ binLimits d true

def FormulaSourceData.offset (d:FormulaSourceData):Nat:=d.limits.foldl max 0 + 1

theorem formulaDataBounded (d:FormulaSourceData)(o:M)(ho:lit d.offset≤ₚo):d.Bounded o:=by
  have one(i:Nat)(hi:i∈d.limits):(lit i:M)<ₚo:=
     leTrans (litLeModel _ _ (Nat.succ_le_succ (foldMaxLe _ _ _ hi))) ho
  have upd:d.allData.update.Bounded o:=by
    refine ⟨?_,?_,?_⟩
    · intro i hi;apply one;unfold FormulaSourceData.limits;simp [hi]
    · apply one;unfold FormulaSourceData.limits;simp
    · apply one;unfold FormulaSourceData.limits;simp
  have term:d.allData.terms.Bounded o:=by
    apply termDataBounded
    have le:lit d.allData.terms.offset≤ₚ(lit d.offset:M):=by
      apply litLeModel
      unfold TermSourceData.offset FormulaSourceData.offset
      have h:∀i∈d.allData.terms.limits,i≤d.limits.foldl max 0:=by
        intro i hi;apply foldMaxLe;unfold FormulaSourceData.limits;simp [hi]
      have aux:∀ (xs:List Nat) (m:Nat),m≤d.limits.foldl max 0→(∀i∈xs,i≤d.limits.foldl max 0)→xs.foldl max m≤d.limits.foldl max 0:=by
        intro xs;induction xs with
        | nil=>intro m hm _;exact hm
        | cons t ts ih=>intro m hm hl;apply ih;exact max_le hm (hl t (by simp));intro i hi;exact hl i (by simp [hi])
      exact Nat.succ_le_succ (aux _ _ (Nat.zero_le _) h)
    exact leTrans le ho
  refine ⟨⟨upd,?_,?_,?_,?_,term,?_,?_,?_,?_⟩,⟨upd,?_,?_,?_⟩,?_,?_⟩
  · intro i hi;apply one;unfold FormulaSourceData.limits;simp [hi]
  · intro i hi;apply one;unfold FormulaSourceData.limits;simp [hi]
  · intro i hi;apply one;unfold FormulaSourceData.limits;simp [hi]
  · intro i hi;apply one;unfold FormulaSourceData.limits;simp [hi]
  · apply one;unfold FormulaSourceData.limits;simp
  · apply one;unfold FormulaSourceData.limits;simp
  · apply one;unfold FormulaSourceData.limits;simp
  · apply one;unfold FormulaSourceData.limits;simp
  · intro i hi;apply one;unfold FormulaSourceData.limits;change i∈d.exCtor.laws at hi;simp [hi]
  · apply one;unfold FormulaSourceData.limits;simp
  · apply one;unfold FormulaSourceData.limits;simp
  · intro l s;refine ⟨?_,?_,?_⟩
    · intro i hi;apply one;cases l <;> cases s <;> simp [FormulaSourceData.limits,atomLimits,hi]
    · apply one;cases l <;> cases s <;> simp [FormulaSourceData.limits,atomLimits]
    · apply one;cases l <;> cases s <;> simp [FormulaSourceData.limits,atomLimits]
  · intro b;refine ⟨?_,?_⟩
    · intro i hi;apply one;cases b <;> simp [FormulaSourceData.limits,binLimits,hi]
    · intro s;apply one;cases b <;> cases s <;> simp [FormulaSourceData.limits,binLimits]
#print axioms formulaSourceDataExists
#print axioms formulaDataBounded
end PALogic.Spec.PA.NumericSyntax.SigmaReceipt.Model

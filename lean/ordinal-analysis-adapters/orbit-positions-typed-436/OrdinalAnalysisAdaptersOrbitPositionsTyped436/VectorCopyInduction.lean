import OrdinalAnalysisAdaptersOrbitPositionsTyped436.CopyCoordinateRep
import OrdinalAnalysisAdaptersOrbitPositionsTyped436.NodeContainsRep
import OrdinalAnalysisAdaptersOrbitPositionsTyped436.SelectedVector
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3000000
universe u
namespace NativeLongAsk.IterativeCollapseTerms
open IterativeCollapseTypes OrderFormation OrderGradedTyping NativeLazyReceipt NativeQuery.NativeSelectedSemantics
open Abstract
variable {g : Nat} {Δ : List Kind} {Γ : List Ty}

theorem rawVectorBankTemplateCopy (g : Nat) : rawVectorBankTemplate (g:=g)=.lam CN (rawCopyCoordinate (.var 1) (.var 0)) := by
  unfold rawVectorBankTemplate
  simp only [Tm.lam,rawCopyCoordinateTerm,Tm.var]

theorem rawVectorBankRun (g : Nat) (v k : Term) (n : Nat) (hk : NumRep n k) :
    ∃ w,NumRep n w∧Value w∧Silent (.app (rawVectorBank (g:=g) v) k) (rawCopyCoordinate v w) := by
  obtain ⟨w,e,hv⟩:=hk
  refine ⟨w,⟨w,.refl _,hv⟩,hv.1,?_⟩
  unfold rawVectorBank
  rw [rawVectorBankTemplateCopy]
  unfold Term.plug
  rw [Term.sub,rawCopyCoordinateSub]
  refine silentTrans (silentAppR e (.lam _ _)) ?_
  change Silent (.app (.lam CN (rawCopyCoordinate (v.ren (·+1)) (.var 0))) w) _
  have q:=silentBeta CN (rawCopyCoordinate (v.ren (·+1)) (.var 0)) hv.1
  unfold Term.plug at q
  simp only [rawCopyCoordinateSub,termSubRen,termSubId,Term.sub] at q
  exact q

theorem rawVectorFnAnyCtx : (vectorFn (g:=g) (Δ:=Δ) (Γ:=Γ)).term=(vectorFn (g:=g) (Δ:=[]) (Γ:=[])).term := by
  unfold vectorFn vectorAt
  simp only [Tm.lam,plPairTerm,rawCopyCoordinateTerm,Tm.weak,Tm.rename,Tm.var]

theorem nodeWitnessVecField {m : Term} (h : NodeWitness g m) : Silent (fieldAt (.arr L PL) 2 m) (vectorFn (g:=g) (Δ:=[]) (Γ:=[])).term := by
  cases h with
  | intro v c a root seed child σ hv=>
    unfold nodePayload fieldAt rawPackageField
    rw [nodeFieldsRaw,rawRecordSub]
    let xs := ((nodeFields v c a root seed child).values.terms).map (fun t=>t.sub σ)
    have e:=rawProjectEval (MFields PL L) (.arr L PL) 2 xs xs rfl (by decide) (nodeFieldsEvaluated v c a root seed child σ hv)
    change Silent _ ((vectorFn (g:=g) (Δ:=_) (Γ:=_)).term.sub σ) at e
    rw [rawVectorFnAnyCtx,closedTmSub] at e
    exact e

namespace Abstract
variable {I : Type u} {lt : I→I→Prop} (wf : WellFounded lt) (sys : RawOccurrences I lt g) [DecidableEq I] [DecidableRel lt]

/-- Actual vector field at the current root, assuming only copy
correctness at strictly smaller occurrence roots at the same class. -/
theorem vectorFromSmallerCopy (a : I) (o : sys.Occ) (ho : sys.contains o a) (node : NodeWitness g (sys.package o))
    (copy : ∀ c,lt (sys.tag c) (sys.tag o)→sys.contains c a→CopyCoordinateAt wf sys a c) : VectorCoordinateAt wf sys a o := by
  intro t x hr
  apply slocalPrefix wf sys a o t (silentAppL (nodeWitnessVecField node) x)
  rcases ho with h|h
  · exact selectedVectorRoot wf sys o h x t hr
  · apply selectedVectorLower wf sys o h x t hr
    intro v e hv rv k hk
    let c := sys.child o a h k hk
    obtain ⟨w,hw,wv,he⟩:=rawVectorBankRun g v k (sys.label a) hk
    exact slocalPrefix wf sys a c t (rawWApplyPrefix he) (copy c (sys.childLess o a h k hk) (sys.childContains o a h k hk) t v rv w hw)

/-- Same-class copy and vector correctness by root induction. The
strict class premise supplies pack only for smaller classes; no
same-class global representability premise occurs. -/
theorem vectorCopyAtClass (a : I) (hlo : ∀ o,sys.contains o a→∀ b,lt b a→lt b (sys.tag o))
    (node : ∀ o,NodeWitness g (sys.package o))
    (contains : ∀ o,sys.contains o a→∀ k,NumRep (sys.label a) k→∃ n,n≠0 ∧ NumRep n (.app (fieldAt (.arr CN CN) 10 (sys.package o)) k))
    (pack : ∀ b,lt b a→PackCoordinateAt wf sys b) :
    ∀ o,sys.contains o a→VectorCoordinateAt wf sys a o ∧ CopyCoordinateAt wf sys a o := by
  intro o
  induction o using (rawOccurrenceWF sys wf).induction with
  | h o ih=>
    intro ho
    have vec := vectorFromSmallerCopy wf sys a o ho (node o) (fun c h hc=>(ih c h hc).2)
    exact ⟨vec,copyCoordinateRepAt wf sys a o (hlo o ho) (node o) (contains o ho) vec pack⟩

#print axioms vectorCopyAtClass
end Abstract
end NativeLongAsk.IterativeCollapseTerms

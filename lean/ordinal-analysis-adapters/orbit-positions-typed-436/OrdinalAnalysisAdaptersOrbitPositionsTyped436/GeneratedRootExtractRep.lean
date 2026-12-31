import OrdinalAnalysisAdaptersOrbitPositionsTyped436.GeneratedRootExtract
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2500000
universe u
namespace NativeLongAsk.IterativeCollapseTerms
open IterativeCollapseTypes OrderFormation OrderGradedTyping NativeQuery.NativeSelectedSemantics NativeLazyReceipt
open NativeLongAsk.ParametricPR.Typed (MaskRep CmpRep)
open Abstract
variable {g : Nat} {Δ : List Kind} {Γ : List Ty}

theorem nodeExtractField (valid : Tm g Δ Γ ValidTy) (before : Tm g Δ Γ BeforeTy)
    (tag : Tm g Δ Γ CN) (root : Tm g Δ Γ J) (seed : Tm g Δ Γ L) (child : Tm g Δ Γ ChildTy)
    (σ : Nat→Term) (hv : Value (tag.term.sub σ)) :
    Silent (fieldAt (arrows [CN,PL] L) 1 (nodePayload valid before tag root seed child σ)) ((nodeFields valid before tag root seed child).extract.term.sub σ) := by
  unfold nodePayload fieldAt rawPackageField
  rw [nodeFieldsRaw,rawRecordSub]
  let xs := ((nodeFields valid before tag root seed child).values.terms).map (fun t=>t.sub σ)
  exact rawProjectEval (MFields PL L) (arrows [CN,PL] L) 1 xs xs rfl (by decide) (nodeFieldsEvaluated valid before tag root seed child σ hv)

theorem nodeExtractRootLiteral {a : Nat} {P : Nat→Nat} {R : Nat→Nat→Nat} {m child : Term}
    (h : NodeOrigin g a P R m child) (ha : P a≠0) (k p pv : Term) (hk : NumRep a k) (pe : Silent p pv) (hp : Value pv) :
    Silent (.app (.app (fieldAt (arrows [CN,PL] L) 1 m) k) p) (rawTop pv) := by
  cases h with
  | intro v c tag root seed child σ hv ht hP hR =>
    refine silentTrans (silentAppL (silentAppL (nodeExtractField v c tag root seed child σ hv) k) p) ?_
    obtain ⟨fallback,he⟩:=rawExtractShape v c tag root seed child
    rw [he,rawExtractBodySub]
    exact rawExtractRootRunPending _ _ _ _ k p pv P R a hP hR ht ha hk pe hp

namespace Abstract
variable {I : Type u} {lt : I→I→Prop} (wf : WellFounded lt) (sys : RawOccurrences I lt g) [DecidableEq I] [DecidableRel lt]

theorem nodeExtractRootRep {b : I} (o : sys.Occ) (hb : sys.tag o=b)
    {P : Nat→Nat} {R : Nat→Nat→Nat} {child : Term} (h : NodeOrigin g (sys.label b) P R (sys.package o) child)
    (ha : P (sys.label b)≠0) (t : ClassTree wf b) (p k : Term) (hk : NumRep (sys.label b) k)
    (hr : SLocal wf sys b o t p) :
    STree wf sys b t (.app (.app (fieldAt (arrows [CN,PL] L) 1 (sys.package o)) k) p) := by
  obtain ⟨v,e,hv,rep⟩:=(slocalEq wf sys b o t p).mp hr
  have rep' : STree wf sys b t (rawTop v) := by simpa only [hb,ite_true] using rep
  exact streePrefix wf sys b t (nodeExtractRootLiteral h ha k p v hk e hv) rep'

#print axioms nodeExtractRootLiteral
#print axioms nodeExtractRootRep
end Abstract
end NativeLongAsk.IterativeCollapseTerms

import OrdinalAnalysisAdaptersOrbitPositionsTyped436.RawSeedSyntax
import OrdinalAnalysisAdaptersOrbitPositionsTyped436.GeneratedNodeOrigin
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3000000
namespace NativeLongAsk.IterativeCollapseTerms
open IterativeCollapseTypes OrderFormation OrderGradedTyping NativeLazyReceipt NativeQuery.NativeSelectedSemantics
open NativeLongAsk.ParametricPR.Typed (MaskRep CmpRep)

def rawSeedAt (v c a seed child b : Term) : Term := rawChooseLazy L (.app (rawContainsFn v c a) b) rawLZero
    (rawChooseLazy L (rawEqZero b a) seed (rawChildSeed (.app child b) b))
def rawSeedFn (v c a seed child : Term) : Term := .lam CN
    (rawSeedAt (v.ren (·+1)) (c.ren (·+1)) (a.ren (·+1)) (seed.ren (·+1)) (child.ren (·+1)) (.var 0))

variable {g : Nat} {Δ : List Kind} {Γ : List Ty}
theorem nodeSeedTerm (valid : Tm g Δ Γ ValidTy) (before : Tm g Δ Γ BeforeTy)
    (tag : Tm g Δ Γ CN) (root : Tm g Δ Γ J) (seed : Tm g Δ Γ L) (child : Tm g Δ Γ ChildTy) :
    (nodeFields valid before tag root seed child).seed.term=rawSeedFn valid.term before.term tag.term seed.term child.term := by
  change Term.lam CN (rawChooseLazy L (.app ((rawContainsFn valid.term before.term tag.term).ren (·+1)) (.var 0)) rawLZero
    (rawChooseLazy L (rawEqZero (.var 0) (tag.term.ren (·+1))) (seed.term.ren (·+1))
      (rawChildSeed (.app (child.term.ren (·+1)) (.var 0)) (.var 0)))) = _
  have renSub (t : Term) (r : Nat→Nat) : t.ren r=t.sub (fun i=>.var (r i)) := by rw [←termSubRen,termSubId]
  have e : (rawContainsFn valid.term before.term tag.term).ren (·+1) =
      rawContainsFn (valid.term.ren (·+1)) (before.term.ren (·+1)) (tag.term.ren (·+1)) := by
    rw [renSub,rawContainsFnSub,←renSub,←renSub,←renSub]
  rw [e]
  rfl

theorem rawSeedAtSub (v c a seed child b : Term) (σ : Nat→Term) : (rawSeedAt v c a seed child b).sub σ=
    rawSeedAt (v.sub σ) (c.sub σ) (a.sub σ) (seed.sub σ) (child.sub σ) (b.sub σ) := by
  have h0 : rawLZero.sub σ=rawLZero:=closedTmSub (lZero (g:=0) (Δ:=[]) (Γ:=[])) _
  simp only [rawSeedAt,rawChooseSub,rawContainsFnSub,rawEqZeroSub,rawChildSeedSub,Term.sub,h0]
theorem rawSeedFnSub (v c a seed child : Term) (σ : Nat→Term) : (rawSeedFn v c a seed child).sub σ=
    rawSeedFn (v.sub σ) (c.sub σ) (a.sub σ) (seed.sub σ) (child.sub σ) := by
  simp only [rawSeedFn,Term.sub,rawSeedAtSub,termSubLift,Term.upSub]

theorem rawSeedFnRun (v c a seed child k : Term) (P : Nat→Nat) (R : Nat→Nat→Nat) (i j : Nat)
    (hp : MaskRep P v) (hr : CmpRep R c) (ha : NumRep i a) (hk : NumRep j k) :
    ∃ (w : Term) (_e : Silent k w) (_hw : NumValue j w),Silent (.app (rawSeedFn v c a seed child) k)
      (if containsValue P R i j=0 then rawLZero else if j=i then seed else rawChildSeed (.app child w) w) := by
  obtain ⟨w,e,hw⟩:=hk
  refine ⟨w,e,hw,silentTrans (silentAppR e (.lam _ _)) ?_⟩
  unfold rawSeedFn
  have h:=silentBeta CN (rawSeedAt (v.ren (·+1)) (c.ren (·+1)) (a.ren (·+1)) (seed.ren (·+1)) (child.ren (·+1)) (.var 0)) hw.1
  unfold Term.plug at h
  simp only [rawSeedAtSub,termSubRen,termSubId,Term.sub] at h
  refine silentTrans h ?_
  unfold rawSeedAt
  refine silentTrans (rawChooseLazyRun L _ _ _ ((rawContainsFnRep v c a P R i hp hr ha) j w ⟨w,.refl _,hw⟩)) ?_
  by_cases h:containsValue P R i j=0
  · simp only [h,ite_true];exact .refl _
  · simp only [h,ite_false]
    have e:=rawEqZeroRep w a ⟨w,.refl _,hw⟩ ha
    by_cases h':j=i
    · simp only [h',ite_true] at e ⊢; exact rawChooseLazyRun L _ _ _ e
    · simp only [h',ite_false] at e ⊢; exact rawChooseLazyRun L _ _ _ e

/-- Actual source seed data, retaining the exact lexical template and
its raw seed result. This extends the earlier node origin witness with
one additional field, without assuming seed correctness. -/
inductive NodeSeedOrigin (g a : Nat) (P : Nat→Nat) (R : Nat→Nat→Nat) : Term→Term→Term→Prop
  | intro {Δ : List Kind} {Γ : List Ty} (valid : Tm g Δ Γ ValidTy) (before : Tm g Δ Γ BeforeTy)
      (tag : Tm g Δ Γ CN) (root : Tm g Δ Γ J) (seed : Tm g Δ Γ L) (child : Tm g Δ Γ ChildTy)
      (σ : Nat→Term) (hv : Value (tag.term.sub σ)) (ht : NumRep a (tag.term.sub σ))
      (hp : MaskRep P (valid.term.sub σ)) (hr : CmpRep R (before.term.sub σ)) :
      NodeSeedOrigin g a P R (nodePayload valid before tag root seed child σ) (child.term.sub σ) (seed.term.sub σ)

theorem NodeSeedOrigin.origin {g a : Nat} {P : Nat→Nat} {R : Nat→Nat→Nat} {m child seed : Term}
    (h : NodeSeedOrigin g a P R m child seed) : NodeOrigin g a P R m child := by
  cases h with | intro v c t r s f σ hv ht hp hr=>exact .intro v c t r s f σ hv ht hp hr

theorem nodeSeedField (valid : Tm g Δ Γ ValidTy) (before : Tm g Δ Γ BeforeTy)
    (tag : Tm g Δ Γ CN) (root : Tm g Δ Γ J) (seed : Tm g Δ Γ L) (child : Tm g Δ Γ ChildTy)
    (σ : Nat→Term) (hv : Value (tag.term.sub σ)) :
    Silent (rawProject (MFields PL L) (.arr CN L) 0 (nodePayload valid before tag root seed child σ))
      (rawSeedFn (valid.term.sub σ) (before.term.sub σ) (tag.term.sub σ) (seed.term.sub σ) (child.term.sub σ)) := by
  unfold nodePayload
  rw [nodeFieldsRaw,rawRecordSub]
  let xs := ((nodeFields valid before tag root seed child).values.terms).map (fun t=>t.sub σ)
  have e:=rawProjectEval (MFields PL L) (.arr CN L) 0 xs xs rfl (by decide) (nodeFieldsEvaluated valid before tag root seed child σ hv)
  change Silent _ ((nodeFields valid before tag root seed child).seed.term.sub σ) at e
  rw [nodeSeedTerm,rawSeedFnSub] at e
  exact e

theorem NodeSeedOrigin.read {g a : Nat} {P : Nat→Nat} {R : Nat→Nat→Nat} {m child seed : Term}
    (h : NodeSeedOrigin g a P R m child seed) (b : Nat) (k : Term) (hk : NumRep b k) :
    ∃ (w : Term) (_e : Silent k w) (_hw : NumValue b w),Silent (.app (rawProject (MFields PL L) (.arr CN L) 0 m) k)
      (if containsValue P R a b=0 then rawLZero else if b=a then seed else rawChildSeed (.app child w) w) := by
  cases h with
  | intro v c tag root seed child σ hv ht hp hr=>
    obtain ⟨w,e,hw,h⟩:=rawSeedFnRun _ _ _ _ _ k P R a b hp hr ht hk
    exact ⟨w,e,hw,silentTrans (silentAppL (nodeSeedField v c tag root seed child σ hv) k) h⟩

#print axioms NodeSeedOrigin.read
end NativeLongAsk.IterativeCollapseTerms

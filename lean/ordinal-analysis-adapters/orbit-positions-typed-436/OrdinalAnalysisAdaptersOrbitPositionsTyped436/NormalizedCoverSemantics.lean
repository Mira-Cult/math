import OrdinalAnalysisAdaptersOrbitPositionsTyped436.BoundedCoverSemantics
set_option autoImplicit false
namespace NativeLongAsk.IterativeCollapseTerms
open NativeLazyReceipt NativeQuery.NativeSelectedSemantics
open NativeLongAsk.ParametricPR NativeLongAsk.ParametricPR.Typed
open NativeQuery.NativeChurchBuilders (PairType)
open OrderPotential OrderFormation OrderGradedTyping IterativeCollapseTypes
open Aperture.Bridge Aperture.Code
variable {g : Nat} {Δ : List Kind} {Γ : List Ty}

theorem rawScanStepSub (cmp branch target : Term) (f : Nat→Term) :
    (rawScanStep cmp branch target).sub f=rawScanStep (cmp.sub f) (branch.sub f) (target.sub f) := by
  simp only [rawScanStep,Term.sub,rawPairSub,rawSuccSub,rawChooseSub,pairFstSub,pairSndSub,
    canonicalNumeralSub,termSubLift]
  rfl

theorem rawLeastAboveSub (cmp branch target bound : Term) (f : Nat→Term) :
    (rawLeastAbove cmp branch target bound).sub f=
      rawLeastAbove (cmp.sub f) (branch.sub f) (target.sub f) (bound.sub f) := by
  simp only [rawLeastAbove,rawClosedUnarySub,pairSndSub,Term.sub,rawSuccSub,rawScanStepSub,
    rawPairSub,canonicalNumeralSub]

def normalizeIndex (cmp : Nat→Nat→Nat) (branch cover : Nat→Nat) : Nat→Nat
  | 0=>0
  | k+1=>let old:=branch (normalizeIndex cmp branch cover k)
          let new:=branch (k+1)
          let target:=if cmp old new=0 then old else new
          unary pred (scanAbove cmp branch target (cover target+1))

def rawNormalizeStep (cmp branch cover : Term) : Term :=
  let i:=pairFstTerm CN CN (.var 0)
  let prior:=pairSndTerm CN CN (.var 0)
  let old:=Term.app (branch.ren (·+1)) prior
  let new:=Term.app (branch.ren (·+1)) (rawSucc i)
  let target:=rawChooseLazy CN (.app (.app (cmp.ren (·+1)) old) new) old new
  let bound:=Term.app (cover.ren (·+1)) target
  .lam (PairType CN CN) (rawPair CN CN (rawSucc i)
    (rawLeastAbove (cmp.ren (·+1)) (branch.ren (·+1)) target bound))

def rawNormalizedChild (cmp branch cover n : Term) : Term :=
  pairSndTerm CN CN (.app (.app (.spec n (PairType CN CN)) (rawNormalizeStep cmp branch cover))
    (rawPair CN CN (NativeLongAsk.numeral 0) (NativeLongAsk.numeral 0)))

theorem normalizedChildTerm (cmp : Tm g Δ Γ CTy) (branch cover : Tm g Δ Γ CoverFn) (n : Tm g Δ Γ CN) :
    (normalizedChildIndex cmp branch cover n).term=rawNormalizedChild cmp.term branch.term cover.term n.term := by
  simp only [normalizedChildIndex,rawNormalizedChild,numSndTerm,cnIterTerm,numPairTerm,cnTerm]
  congr 1

theorem rawNormalizeStepApply (cmp branch cover p : Term) (vp : Value p) :
    Silent (.app (rawNormalizeStep cmp branch cover) p)
      (let i:=pairFstTerm CN CN p
       let prior:=pairSndTerm CN CN p
       let old:=Term.app branch prior
       let new:=Term.app branch (rawSucc i)
       let target:=rawChooseLazy CN (.app (.app cmp old) new) old new
       let bound:=Term.app cover target
       rawPair CN CN (rawSucc i) (rawLeastAbove cmp branch target bound)) := by
  let i:=pairFstTerm CN CN (.var 0)
  let prior:=pairSndTerm CN CN (.var 0)
  let old:=Term.app (branch.ren (·+1)) prior
  let new:=Term.app (branch.ren (·+1)) (rawSucc i)
  let target:=rawChooseLazy CN (.app (.app (cmp.ren (·+1)) old) new) old new
  let bound:=Term.app (cover.ren (·+1)) target
  have h:=silentBeta (PairType CN CN) (rawPair CN CN (rawSucc i)
    (rawLeastAbove (cmp.ren (·+1)) (branch.ren (·+1)) target bound)) vp
  unfold Term.plug at h
  simp only [i,prior,old,new,target,bound,rawPairSub,rawSuccSub,rawLeastAboveSub,rawChooseSub,
    pairFstSub,pairSndSub,Term.sub,termSubRen,termSubId] at h
  exact h

theorem rawNormalizeIteration (cmp branch cover : Term) (mc : Nat→Nat→Nat) (mb cv : Nat→Nat)
    (hc : CmpRep mc cmp) (hb : MaskRep mb branch) (hv : MaskRep cv cover) :
    ∀ k, ∃ p, ValueIteration (rawNormalizeStep cmp branch cover) k
      (rawPair CN CN (NativeLongAsk.numeral 0) (NativeLongAsk.numeral 0)) p ∧
      PairNumValue k (normalizeIndex mc mb cv k) p := by
  intro k
  induction k with
  | zero=>
    have h:=rawPairNumRep (canonicalNumRep 0) (canonicalNumRep 0)
    exact ⟨_,.zero _ (.gen _ _),.gen _ _,rawFstNumRep h,rawSndNumRep h⟩
  | succ k ih=>
    obtain ⟨p,hi,hp⟩:=ih
    let i:=pairFstTerm CN CN p
    let prior:=pairSndTerm CN CN p
    let old:=Term.app branch prior
    let new:=Term.app branch (rawSucc i)
    let target:=rawChooseLazy CN (.app (.app cmp old) new) old new
    let bound:=Term.app cover target
    let a:=mb (normalizeIndex mc mb cv k)
    let b:=mb (k+1)
    let c:=if mc a b=0 then a else b
    have ha:=hb _ prior hp.2.2
    have hb':=hb _ (rawSucc i) (rawSuccRep i hp.2.1)
    have hchoice:=rawChooseLazyRun CN (.app (.app cmp old) new) old new (hc _ _ old new ha hb')
    have ht : NumRep c target := by
      by_cases e:mc a b=0
      · rw [ite_eq_left e] at hchoice
        exact numRepPrefix hchoice (by simpa [c,e] using ha)
      · rw [ite_eq_right e] at hchoice
        exact numRepPrefix hchoice (by simpa [c,e] using hb')
    have hbound:=hv c target ht
    have res:=rawLeastAboveRep cmp branch target bound mc mb c (cv c) hc hb ht hbound
    have hnew:=rawPairNumRep (rawSuccRep i hp.2.1) res
    refine ⟨_,.succ hi (rawNormalizeStepApply cmp branch cover p hp.1) (.gen _ _),.gen _ _,rawFstNumRep hnew,?_⟩
    exact rawSndNumRep hnew

theorem normalizedChildRep (cmp : Tm g Δ Γ CTy) (branch cover : Tm g Δ Γ CoverFn) (n : Tm g Δ Γ CN)
    (mc : Nat→Nat→Nat) (mb cv : Nat→Nat) (k : Nat)
    (hc : CmpRep mc cmp.term) (hb : MaskRep mb branch.term) (hv : MaskRep cv cover.term)
    (hn : NumRep k n.term) : NumRep (normalizeIndex mc mb cv k) (normalizedChildIndex cmp branch cover n).term := by
  rw [normalizedChildTerm]
  obtain ⟨p,hp,h⟩:=rawNormalizeIteration cmp.term branch.term cover.term mc mb cv hc hb hv k
  have e:=numEliminate hn (PairType CN CN) (.lam _ _) (.gen _ _) hp
  exact numRepPrefix (silentAppL (silentSpec e CN) _) h.2.2

#print axioms normalizedChildTerm
#print axioms normalizedChildRep
end NativeLongAsk.IterativeCollapseTerms

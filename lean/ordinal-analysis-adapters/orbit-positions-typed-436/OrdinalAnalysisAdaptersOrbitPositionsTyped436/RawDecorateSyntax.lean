import OrdinalAnalysisAdaptersOrbitPositionsTyped436.ExactNormalizedLookup
import OrdinalAnalysisAdaptersOrbitPositionsTyped436.RawDecoratedTerms
import OrdinalAnalysisAdaptersOrbitPositionsTyped436.PureCollapseIndex
import OrdinalAnalysisAdaptersOrbitPositionsTyped436.RawPrependSemantics
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option linter.unusedSimpArgs false
set_option backward.isDefEq.respectTransparency false
namespace NativeLongAsk.IterativeCollapseTerms
open NativeLazyReceipt NativeQuery.NativeSelectedSemantics
open NativeLongAsk.ParametricPR.Typed
open NativeLongAsk.OrderSemantic.OrbitPosition
open ClassicalBuchholz.GeneralNumeric
open ParameterFreeReaders.Buchholz (code uncode code_uncode)
open Aperture.Bridge Aperture.Code
open NativeQuery.NativeChurchBuilders (PairType)
open OrderFormation OrderGradedTyping IterativeCollapseTypes
variable {g : Nat} {Δ : List Kind} {Γ : List Ty}

def rawDecorateZero : Term := .lam CN (rawJLeaf (rawSucc (.var 0)))
def rawDecorateSuccResult (branch child : Term) : Term :=
  .lam CN (rawJSucc (rawSucc (.var 0))
    (.app (child.ren (·+1)) (.app (.app (.app (branch.ren (·+1)) (.var 0))
      (NativeLongAsk.numeral 0)) (NativeLongAsk.numeral 0))))
def rawDecorateSucc (branch : Term) : Term :=
  .lam DecorateR (rawDecorateSuccResult (branch.ren (·+1)) (.var 0))

def rawLabelCover (cover : Term) : Term :=
  .lam CN (.app (cover.ren (·+1)) (rawClosedUnary pred (.var 0)))
def rawDecorateChild (branch cover cmp children : Term) : Term :=
  let lift:=fun (t:Term)=>t.ren (·+1)
  let k:=rawNormalizedChild (lift cmp) (lift branch) (lift cover) (.var 0)
  .lam CN (.app (.app (lift children) k) (.app (lift branch) k))
def rawDecorateNumBody (branch cover cmp children a : Term) : Term :=
  let bf:=Term.app (Term.app branch a) (NativeLongAsk.numeral 0)
  let cf:=Term.app cover a
  rawJLimit (rawSucc a) (rawLabelCover cf) (rawDecorateChild bf cf cmp children)
def rawDecorateNumResult (branch cover cmp children : Term) : Term :=
  let lift:=fun (t:Term)=>t.ren (·+1)
  .lam CN (rawDecorateNumBody (lift branch) (lift cover) (lift cmp) (lift children) (.var 0))
def rawDecorateNum (branch cover cmp : Term) : Term :=
  .lam (.arr CN DecorateR) (rawDecorateNumResult (branch.ren (·+1)) (cover.ren (·+1))
    (cmp.ren (·+1)) (.var 0))
def rawDecorateHigh : Term := .lam CN (.lam (.arr W DecorateR) rawDecorateZero)
def rawDecorate (t branch cover cmp : Term) : Term :=
  apps (.spec t DecorateR) [rawDecorateZero,rawDecorateSucc branch,rawDecorateNum branch cover cmp,rawDecorateHigh]

theorem rawDecorateZeroExact : (decorateZero (g:=g) (Δ:=Δ) (Γ:=Γ)).term=rawDecorateZero := rfl
theorem rawDecorateSuccExact (branch : Tm g Δ Γ BranchTable) :
    (decorateSucc branch).term=rawDecorateSucc branch.term := rfl
theorem rawDecorateNumExact (branch : Tm g Δ Γ BranchTable) (cover : Tm g Δ Γ CoverTable)
    (cmp : Tm g Δ Γ CTy) :
    (decorateNum branch cover cmp).term=rawDecorateNum branch.term cover.term cmp.term := by
  simp only [decorateNum,rawDecorateNum,rawDecorateNumResult,rawDecorateNumBody,
    rawLabelCover,rawDecorateChild,Tm.lam,rawJLimitTerm,cnSuccTerm,normalizeIndex,
    codeUnaryTermRaw,normalizedChildTerm,cnTerm,Tm.app,Tm.weak,Tm.rename,weakenPrefix]
  rfl

theorem rawDecorateExact (t : Tm g Δ Γ L) (branch : Tm g Δ Γ BranchTable)
    (cover : Tm g Δ Γ CoverTable) (cmp : Tm g Δ Γ CTy) :
    (decorateRaw t branch cover cmp).term=rawDecorate t.term branch.term cover.term cmp.term := by
  unfold decorateRaw rawDecorate
  rw [lFoldTerm]
  simp only [Values.terms,rawDecorateZeroExact,rawDecorateSuccExact,rawDecorateNumExact]
  rfl

theorem rawNormalizeStepSub (cmp branch cover : Term) (f : Nat→Term) :
    (rawNormalizeStep cmp branch cover).sub f=
      rawNormalizeStep (cmp.sub f) (branch.sub f) (cover.sub f) := by
  simp only [rawNormalizeStep,Term.sub,rawPairSub,rawSuccSub,rawLeastAboveSub,rawChooseSub,
    pairFstSub,pairSndSub,termSubLift]
  rfl

theorem rawNormalizedChildSub (cmp branch cover n : Term) (f : Nat→Term) :
    (rawNormalizedChild cmp branch cover n).sub f=
      rawNormalizedChild (cmp.sub f) (branch.sub f) (cover.sub f) (n.sub f) := by
  simp only [rawNormalizedChild,Term.sub,pairSndSub,rawNormalizeStepSub,rawPairSub,canonicalNumeralSub]

theorem rawLabelCoverSub (cover : Term) (f : Nat→Term) :
    (rawLabelCover cover).sub f=rawLabelCover (cover.sub f) := by
  simp only [rawLabelCover,Term.sub,termSubLift,rawClosedUnarySub]
  rfl
theorem rawDecorateChildSub (branch cover cmp children : Term) (f : Nat→Term) :
    (rawDecorateChild branch cover cmp children).sub f=
      rawDecorateChild (branch.sub f) (cover.sub f) (cmp.sub f) (children.sub f) := by
  simp only [rawDecorateChild,Term.sub,termSubLift,rawNormalizedChildSub]
  rfl
theorem rawDecorateNumBodySub (branch cover cmp children a : Term) (f : Nat→Term) :
    (rawDecorateNumBody branch cover cmp children a).sub f=
      rawDecorateNumBody (branch.sub f) (cover.sub f) (cmp.sub f) (children.sub f) (a.sub f) := by
  simp only [rawDecorateNumBody,rawJLimitSub,rawSuccSub,rawLabelCoverSub,rawDecorateChildSub,Term.sub,canonicalNumeralSub]
theorem rawDecorateNumResultSub (branch cover cmp children : Term) (f : Nat→Term) :
    (rawDecorateNumResult branch cover cmp children).sub f=
      rawDecorateNumResult (branch.sub f) (cover.sub f) (cmp.sub f) (children.sub f) := by
  simp only [rawDecorateNumResult,Term.sub,rawDecorateNumBodySub,termSubLift]
  rfl
theorem rawDecorateSuccResultSub (branch child : Term) (f : Nat→Term) :
    (rawDecorateSuccResult branch child).sub f=rawDecorateSuccResult (branch.sub f) (child.sub f) := by
  simp only [rawDecorateSuccResult,Term.sub,rawJSuccSub,rawSuccSub,termSubLift,canonicalNumeralSub]
  rfl

theorem rawNormalizedChildRep (cmp branch cover n : Term) (mc : Nat→Nat→Nat) (mb cv : Nat→Nat)
    (k : Nat) (hc : CmpRep mc cmp) (hb : MaskRep mb branch) (hv : MaskRep cv cover)
    (hn : NumRep k n) : NumRep (normalizeIndex mc mb cv k) (rawNormalizedChild cmp branch cover n) := by
  obtain ⟨p,hp,h⟩:=rawNormalizeIteration cmp branch cover mc mb cv hc hb hv k
  have e:=numEliminate hn (PairType CN CN) (.lam _ _) (.gen _ _) hp
  exact numRepPrefix (silentAppL (silentSpec e CN) _) h.2.2

def BranchTableSemantics {I : Index} (C : CoherentTags I) (branch : Term) : Prop :=
  ∀ a, rawLabels I a → ∀ t, NumRep (code a) t → BranchRep C a (.app branch t)
def CoverTableSemantics {I : Index} (C : CoherentTags I) (q : Nat→Nat→Nat) (cover : Term) : Prop :=
  ∀ a, rawLabels I a → domain C a=.numeric → ∀ t, NumRep (code a) t → CoverRep C q a (.app cover t)

theorem rawNormalizedLookupRep {I : Index} (P : PRIndexPresentation I) (C : CoherentTags I)
    (e : Encoding I) (S : ImmediateSuccessors C) (q : Nat→Nat→Nat) (hq : HasTagCover C q)
    (cmp branch cover raw n : Term)
    (hc : CmpRep (test (ClassicalBuchholz.GeneralNumeric.comparePR P.cmp)) cmp)
    (hb : BranchTableSemantics C branch) (hv : CoverTableSemantics C q cover)
    (a : RawTerm) (ha : rawLegal I a=true) (hd : domain C a=.numeric)
    (hr : NumRep (code a) raw) (k : Nat) (hn : NumRep k n) :
    NumRep (normalizedIndex C e S a ha hd k)
      (rawNormalizedChild cmp (.app (.app branch raw) (NativeLongAsk.numeral 0)) (.app cover raw) n) := by
  let branchFn:=Term.app (Term.app branch raw) (NativeLongAsk.numeral 0)
  let coverFn:=Term.app cover raw
  let mc:=test (ClassicalBuchholz.GeneralNumeric.comparePR P.cmp)
  let mb:=typedRawBranch C a
  let cv:=typedRawCover C q a
  have hf:=hb a (rawLegalLabels _ ha) raw hr
  have hbranch:MaskRep mb branchFn:=fun j t ht=>branchNumRep hf.apply ht
  have hv':=hv a (rawLegalLabels _ ha) hd raw hr
  have hcover:MaskRep cv coverFn:=by
    intro j t ht
    have ht' : NumRep (code (uncode j)) t := by rw [code_uncode];exact ht
    exact hv'.apply (uncode j) t ht'
  have h:=rawNormalizedChildRep cmp branchFn coverFn n mc mb cv k hc hbranch hcover hn
  rw [normalizeCmpCongr mc (typedRawCmp I) mb cv (rawBranchCompareCongr P C e a ha hd) k,
    normalizeIndexExact C e S q hq a ha hd k] at h
  exact h

#print axioms rawDecorateExact
#print axioms rawNormalizedLookupRep
end NativeLongAsk.IterativeCollapseTerms

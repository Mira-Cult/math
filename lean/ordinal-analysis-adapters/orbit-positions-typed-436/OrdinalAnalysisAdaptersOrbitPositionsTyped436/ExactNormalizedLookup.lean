import OrdinalAnalysisAdaptersOrbitPositionsTyped436.RawCoverTableSemantics
import OrdinalAnalysisAdaptersOrbitPositionsTyped436.RawBranchTableSemantics
import OrdinalAnalysisAdaptersOrbitPositionsTyped436.NormalizedCoverExact
import OrdinalAnalysisAdaptersBuchholzMathlib436.GeneralNumericCompare
import OrdinalAnalysisAdaptersOrbitPositionsBuchholz436.GeneralRawExact
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option linter.unusedSimpArgs false
namespace NativeLongAsk.IterativeCollapseTerms
open NativeLazyReceipt NativeQuery.NativeSelectedSemantics
open NativeLongAsk.ParametricPR NativeLongAsk.ParametricPR.Typed
open NativeLongAsk.OrderSemantic.OrbitPosition
open ClassicalBuchholz.GeneralNumeric
open ParameterFreeReaders.Buchholz (code uncode uncode_code code_uncode)
open Aperture.Bridge Aperture.Code
open OrderFormation OrderGradedTyping IterativeCollapseTypes
variable {g : Nat} {Δ : List Kind} {Γ : List Ty}

/-- The old PR comparator can retain an arbitrary padded invalid block.
Every numerical raw branch uses only admitted tags. -/
theorem indexCmpOfPresentation {I : Index} (P : PRIndexPresentation I) (cmp : Term)
    (hc : CmpRep (test P.cmp) cmp)
    (bit : ∀ a b, test P.cmp a b=0 ∨ test P.cmp a b=1) : IndexCmpRep I cmp := by
  intro a b va vb t u ht hu
  have h:=hc a b t u ht hu
  cases e:I.before a b with
  | false=>
    have hn:test P.cmp a b≠1:=fun hh=>by have hh' := (P.compareExact a b va vb).mp hh;rw [e] at hh';contradiction
    rcases bit a b with hz|ho
    · rw [hz] at h;exact h
    · exact False.elim (hn ho)
  | true=>
    have he: test P.cmp a b=1:=(P.compareExact a b va vb).mpr e
    rw [he] at h
    exact h

theorem rawCompareFnRep (cmp : Tm g Δ Γ CTy) (cp : PR 2)
    (hc : CmpRep (test cp) cmp.term) :
    CmpRep (test (ClassicalBuchholz.GeneralNumeric.comparePR cp)) (rawCompareFn cmp).term := by
  intro a b t u ht hu
  have z:MaskRep (fun _=>0) (zeroFn (g:=g) (Δ:=Δ) (Γ:=Γ)).term:=zeroMaskRawRep
  have h:=cmpFnRep (NativeLongAsk.ParametricPR.General.comparePR .cmp) zeroFn cmp (fun _=>0)
    (test cp) z hc a b t u ht hu
  have e:=evalSpecialize (NativeLongAsk.ParametricPR.General.comparePR .cmp) (.zero : PR 1) cp
    (cons a (cons b Fin.elim0))
  simp only [NativeLongAsk.ParametricPR.General.specComparePR,specialize] at e
  have he : cons a (cons b Fin.elim0)=Fin.cases (motive:=fun _ : Fin 2=>Nat) a (fun _=>b) := by
    funext i;exact Fin.cases rfl (fun j=>Fin.cases rfl (fun k=>Fin.elim0 k) j) i
  change test (ClassicalBuchholz.GeneralNumeric.comparePR cp) a b = _ at e
  rw [he] at e
  rw [e]
  exact h

theorem scanAboveBranchCongr (mc1 mc2 : Nat→Nat→Nat) (mb : Nat→Nat)
    (h : ∀ i j,mc1 (mb i) (mb j)=0 ↔ mc2 (mb i) (mb j)=0) (i : Nat) :
    ∀ k,scanAbove mc1 mb (mb i) k=scanAbove mc2 mb (mb i) k := by
  intro k
  induction k with
  | zero=>rfl
  | succ k ih=>
    rw [scanAbove,scanAbove,ih]
    by_cases e:mc1 (mb i) (mb k)=0
    · simp [e,(h i k).mp e]
    · have hne:mc2 (mb i) (mb k)≠0:=fun hh=>e ((h i k).mpr hh)
      simp [e,hne]

theorem normalizeCmpCongr (mc1 mc2 : Nat→Nat→Nat) (mb cv : Nat→Nat)
    (h : ∀ i j,mc1 (mb i) (mb j)=0 ↔ mc2 (mb i) (mb j)=0) (n : Nat) :
    normalizeIndex mc1 mb cv n=normalizeIndex mc2 mb cv n := by
  induction n with
  | zero=>rfl
  | succ n ih=>
    rw [normalizeIndex,normalizeIndex,ih]
    let i:=normalizeIndex mc2 mb cv n
    by_cases e:mc1 (mb i) (mb (n+1))=0
    · have e':mc2 (mb i) (mb (n+1))=0:=(h i _).mp e
      simp only [i,e,e',ite_true]
      rw [scanAboveBranchCongr mc1 mc2 mb h i]
    · have e':mc2 (mb i) (mb (n+1))≠0:=fun hh=>e ((h i _).mpr hh)
      simp only [i,e,e',ite_false]
      rw [scanAboveBranchCongr mc1 mc2 mb h (n+1)]

theorem rawBranchCompareCongr {I : Index} (P : PRIndexPresentation I) (C : CoherentTags I)
    (e : Encoding I) (a : RawTerm) (ha : rawLegal I a=true) (hd : domain C a=.numeric) :
    ∀ i j, test (ClassicalBuchholz.GeneralNumeric.comparePR P.cmp) (typedRawBranch C a i) (typedRawBranch C a j)=0 ↔
      typedRawCmp I (typedRawBranch C a i) (typedRawBranch C a j)=0 := by
  intro i j
  have hi:=rawLegalLabels _ (legalBranch C e a ha (.num i) (by rw [hd];trivial) trivial)
  have hj:=rawLegalLabels _ (legalBranch C e a ha (.num j) (by rw [hd];trivial) trivial)
  rw [ClassicalBuchholz.GeneralNumeric.comparePRExact]
  unfold typedRawBranch typedRawCmp beforeCode
  rw [uncode_code,uncode_code,before_raw P _ _ hi hj,rawBeforeNumExact]
  cases rawBefore I (branch C a (.num i)) (branch C a (.num j)) <;> simp

/-- The actual selected bounded child search realizes precisely the earlier
least-above normalization, even with the concrete PR invalid padding. -/
theorem normalizedLookupRep {I : Index} (P : PRIndexPresentation I)
    (C : CoherentTags I) (e : Encoding I) (S : ImmediateSuccessors C)
    (q : Nat→Nat→Nat) (hq : HasTagCover C q)
    (idx : Tm g Δ Γ IndexFn) (cmp : Tm g Δ Γ CTy) (bottom : Tm g Δ Γ CN)
    (hi : IndexDescRep C q g idx.term) (hc : CmpRep (test P.cmp) cmp.term)
    (bit : ∀ a b,test P.cmp a b=0∨test P.cmp a b=1) (hb : NumRep I.bottom bottom.term)
    (a : RawTerm) (ha : rawLegal I a=true) (hd : domain C a=.numeric)
    (raw n : Tm g Δ Γ CN) (hr : NumRep (code a) raw.term) (k : Nat) (hn : NumRep k n.term) :
    let branchFn:=((branchTable idx cmp bottom).app raw).app (cn 0)
    let coverFn:=(coverTable idx (domainTable idx cmp)).app raw
    NumRep (normalizedIndex C e S a ha hd k)
      (normalizedChildIndex (rawCompareFn cmp) branchFn coverFn n).term := by
  let branchFn:=((branchTable idx cmp bottom).app raw).app (cn 0)
  let coverFn:=(coverTable idx (domainTable idx cmp)).app raw
  let mc:=test (ClassicalBuchholz.GeneralNumeric.comparePR P.cmp)
  let mb:=typedRawBranch C a
  let cv:=typedRawCover C q a
  have hf:=branchTableRep C q idx cmp bottom hi (indexCmpOfPresentation P cmp.term hc bit) hb a
    (rawLegalLabels _ ha) raw.term hr
  have hbranch:MaskRep mb branchFn.term :=fun j t ht=>
    branchNumRep hf.apply ht
  have hdm:DomainTableRep C (domainTable idx cmp).term:=domainTableRep C q idx cmp hi (indexCmpOfPresentation P cmp.term hc bit)
  have hv:=coverTableRep C q idx (domainTable idx cmp) hi hdm a (rawLegalLabels _ ha) hd raw.term hr
  have hcover:MaskRep cv coverFn.term := by
    intro j t ht
    have ht' : NumRep (code (uncode j)) t := by rw [code_uncode];exact ht
    exact hv.apply (uncode j) t ht'
  have h:=normalizedChildRep (rawCompareFn cmp) branchFn coverFn n mc mb cv k
    (rawCompareFnRep cmp P.cmp hc) hbranch hcover hn
  rw [normalizeCmpCongr mc (typedRawCmp I) mb cv (rawBranchCompareCongr P C e a ha hd) k,
    normalizeIndexExact C e S q hq a ha hd k] at h
  exact h

#print axioms normalizedLookupRep
end NativeLongAsk.IterativeCollapseTerms

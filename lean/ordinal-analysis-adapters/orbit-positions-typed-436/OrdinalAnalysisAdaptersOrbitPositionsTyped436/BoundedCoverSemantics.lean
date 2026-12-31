import OrdinalAnalysisAdaptersOrbitPositionsTyped436.CourseTableSemantics
import OrdinalAnalysisAdaptersOrbitPositionsTyped436.RawCoverTerms
set_option autoImplicit false
namespace NativeLongAsk.IterativeCollapseTerms
open NativeLazyReceipt NativeQuery.NativeSelectedSemantics
open NativeLongAsk.ParametricPR NativeLongAsk.ParametricPR.Typed
open NativeQuery.NativeChurchBuilders (PairType)
open OrderPotential OrderFormation OrderGradedTyping IterativeCollapseTypes
open Aperture.Bridge Aperture.Code
variable {g : Nat} {Δ : List Kind} {Γ : List Ty}

def rawClosedUnary (p : PR 1) (x : Term) : Term :=
  rawCompile (embed p) (.lam CN (NativeLongAsk.numeral 0))
    (.lam CN (.lam CN (NativeLongAsk.numeral 0))) (fun _=>x)

theorem rawClosedUnaryRep (p : PR 1) (x : Term) (n : Nat) (h : NumRep n x) :
    NumRep (unary p n) (rawClosedUnary p x) := by
  have r:=rawCompileRep (embed p) _ _ (fun _=>0) (fun _ _=>0) zeroMaskRawRep zeroCmpRawRep
    (fun _=>x) (cons n Fin.elim0) (fun i=>Fin.cases h (fun j=>Fin.elim0 j) i)
  have e:=evalSpecialize (embed p) (.zero : PR 1) (.zero : PR 2) (cons n Fin.elim0)
  rw [specializeEmbed] at e
  change p.eval (cons n Fin.elim0) = eval (embed p) (fun _=>0) (fun _ _=>0) (cons n Fin.elim0) at e
  change NumRep (p.eval (cons n Fin.elim0)) (rawClosedUnary p x)
  rw [e]
  exact r

theorem rawClosedUnarySub (p : PR 1) (x : Term) (f : Nat→Term) :
    (rawClosedUnary p x).sub f=rawClosedUnary p (x.sub f) := by
  unfold rawClosedUnary
  rw [rawCompileSub]
  simp only [Term.sub,canonicalNumeralSub]

def scanAbove (cmp : Nat→Nat→Nat) (branch : Nat→Nat) (target : Nat) : Nat→Nat
  | 0=>0
  | i+1=>let prior:=scanAbove cmp branch target i
          if prior=0 then if cmp target (branch i)=0 then 0 else i+1 else prior

def rawScanStep (cmp branch target : Term) : Term :=
  let i:=pairFstTerm CN CN (.var 0)
  let found:=pairSndTerm CN CN (.var 0)
  let test : Term:=.app (.app (cmp.ren (·+1)) (target.ren (·+1))) (.app (branch.ren (·+1)) i)
  let result:=rawChooseLazy CN found (rawChooseLazy CN test (NativeLongAsk.numeral 0) (rawSucc i)) found
  .lam (PairType CN CN) (rawPair CN CN (rawSucc i) result)

def rawLeastAbove (cmp branch target bound : Term) : Term :=
  rawClosedUnary pred (pairSndTerm CN CN (.app (.app (.spec (rawSucc bound) (PairType CN CN))
    (rawScanStep cmp branch target)) (rawPair CN CN (NativeLongAsk.numeral 0) (NativeLongAsk.numeral 0))))

theorem leastAboveTerm (cmp : Tm g Δ Γ CTy) (branch : Tm g Δ Γ CoverFn)
    (target bound : Tm g Δ Γ CN) :
    (leastAbove cmp branch target bound).term=rawLeastAbove cmp.term branch.term target.term bound.term := by
  simp only [leastAbove,rawLeastAbove,rawClosedUnary,codeUnary,cnTerm,Tm.lam,cnSuccTerm,numPairTerm]
  congr 1

theorem rawScanStepApply (cmp branch target p : Term) (vp : Value p) :
    Silent (.app (rawScanStep cmp branch target) p)
      (rawPair CN CN (rawSucc (pairFstTerm CN CN p))
        (rawChooseLazy CN (pairSndTerm CN CN p)
          (rawChooseLazy CN (.app (.app cmp target) (.app branch (pairFstTerm CN CN p)))
            (NativeLongAsk.numeral 0) (rawSucc (pairFstTerm CN CN p))) (pairSndTerm CN CN p))) := by
  let i:=pairFstTerm CN CN (.var 0)
  let found:=pairSndTerm CN CN (.var 0)
  have h:=silentBeta (PairType CN CN) (rawPair CN CN (rawSucc i)
    (rawChooseLazy CN found (rawChooseLazy CN (.app (.app (cmp.ren (·+1)) (target.ren (·+1)))
      (.app (branch.ren (·+1)) i)) (NativeLongAsk.numeral 0) (rawSucc i)) found)) vp
  unfold Term.plug at h
  simp only [i,found,rawPairSub,rawSuccSub,rawChooseSub,pairFstSub,pairSndSub,Term.sub,
    canonicalNumeralSub,termSubRen,termSubId] at h
  exact h

theorem rawScanIteration (cmp branch target : Term) (mc : Nat→Nat→Nat) (mb : Nat→Nat) (a : Nat)
    (hc : CmpRep mc cmp) (hb : MaskRep mb branch) (ht : NumRep a target) :
    ∀ k, ∃ p, ValueIteration (rawScanStep cmp branch target) k
      (rawPair CN CN (NativeLongAsk.numeral 0) (NativeLongAsk.numeral 0)) p ∧
      PairNumValue k (scanAbove mc mb a k) p := by
  intro k
  induction k with
  | zero=>
    have h:=rawPairNumRep (canonicalNumRep 0) (canonicalNumRep 0)
    change PairNumRep 0 0 (rawPair CN CN (NativeLongAsk.numeral 0) (NativeLongAsk.numeral 0)) at h
    -- The packed syntax itself is already a value.
    have fst:=rawFstNumRep h
    have snd:=rawSndNumRep h
    exact ⟨_,.zero _ (.gen _ _),.gen _ _,fst,snd⟩
  | succ k ih=>
    obtain ⟨p,hi,hp⟩:=ih
    let i:=pairFstTerm CN CN p
    let prior:=pairSndTerm CN CN p
    let test : Term:=.app (.app cmp target) (.app branch i)
    let result:=rawChooseLazy CN prior (rawChooseLazy CN test (NativeLongAsk.numeral 0) (rawSucc i)) prior
    have htest:=hc a (mb k) target (.app branch i) ht (hb k i hp.2.1)
    have hchoose:=rawChooseLazyRun CN test (NativeLongAsk.numeral 0) (rawSucc i) htest
    have hr : NumRep (if mc a (mb k)=0 then 0 else k+1)
        (rawChooseLazy CN test (NativeLongAsk.numeral 0) (rawSucc i)) := by
      by_cases hh:mc a (mb k)=0
      · rw [ite_eq_left hh] at hchoose ⊢
        exact numRepPrefix hchoose (canonicalNumRep 0)
      · rw [ite_eq_right hh] at hchoose ⊢
        exact numRepPrefix hchoose (rawSuccRep i hp.2.1)
    have hsel:=rawChooseLazyRun CN prior (rawChooseLazy CN test (NativeLongAsk.numeral 0) (rawSucc i)) prior hp.2.2
    have hres : NumRep (scanAbove mc mb a (k+1)) result := by
      rw [scanAbove]
      by_cases hh:scanAbove mc mb a k=0
      · rw [ite_eq_left hh] at hsel ⊢
        exact numRepPrefix hsel hr
      · rw [ite_eq_right hh] at hsel ⊢
        exact numRepPrefix hsel hp.2.2
    have hnew:=rawPairNumRep (rawSuccRep i hp.2.1) hres
    exact ⟨_,.succ hi (rawScanStepApply cmp branch target p hp.1) (.gen _ _),
      .gen _ _,rawFstNumRep hnew,rawSndNumRep hnew⟩

theorem rawLeastAboveRep (cmp branch target bound : Term) (mc : Nat→Nat→Nat) (mb : Nat→Nat)
    (a b : Nat) (hc : CmpRep mc cmp) (hb : MaskRep mb branch) (ht : NumRep a target) (hn : NumRep b bound) :
    NumRep (unary pred (scanAbove mc mb a (b+1))) (rawLeastAbove cmp branch target bound) := by
  obtain ⟨p,hp,h⟩:=rawScanIteration cmp branch target mc mb a hc hb ht (b+1)
  have e:=numEliminate (rawSuccRep bound hn) (PairType CN CN) (.lam _ _) (.gen _ _) hp
  have sr:=numRepPrefix (silentAppL (silentSpec e CN) _) h.2.2
  exact rawClosedUnaryRep pred _ _ sr

theorem leastAboveRep (cmp : Tm g Δ Γ CTy) (branch : Tm g Δ Γ CoverFn) (target bound : Tm g Δ Γ CN)
    (mc : Nat→Nat→Nat) (mb : Nat→Nat) (a b : Nat)
    (hc : CmpRep mc cmp.term) (hb : MaskRep mb branch.term)
    (ht : NumRep a target.term) (hn : NumRep b bound.term) :
    NumRep (unary pred (scanAbove mc mb a (b+1))) (leastAbove cmp branch target bound).term := by
  rw [leastAboveTerm]
  exact rawLeastAboveRep _ _ _ _ mc mb a b hc hb ht hn

theorem scanAboveSpec (cmp : Nat→Nat→Nat) (branch : Nat→Nat) (a : Nat) :
    ∀ k, (scanAbove cmp branch a k=0 ∧ ∀ i<k,cmp a (branch i)=0) ∨
      ∃ j<k,scanAbove cmp branch a k=j+1 ∧ cmp a (branch j)≠0 ∧ ∀ i<j,cmp a (branch i)=0 := by
  intro k
  induction k with
  | zero=>exact .inl ⟨rfl,fun i h=>False.elim (Nat.not_lt_zero _ h)⟩
  | succ k ih=>
    rcases ih with ⟨hz,hzero⟩|⟨j,hjk,hj,hpos,hprior⟩
    · by_cases ht:cmp a (branch k)=0
      · left
        refine ⟨by simp [scanAbove,hz,ht],?_⟩
        intro i h
        by_cases eq:i=k
        · subst i;exact ht
        · exact hzero i (by omega)
      · right
        exact ⟨k,by omega,by simp [scanAbove,hz,ht],ht,hzero⟩
    · right
      exact ⟨j,by omega,by simp [scanAbove,hj],hpos,hprior⟩

theorem scanAboveLeast (cmp : Nat→Nat→Nat) (branch : Nat→Nat) (a b : Nat)
    (h : cmp a (branch b)≠0) :
    let j:=unary pred (scanAbove cmp branch a (b+1))
    j≤b ∧ cmp a (branch j)≠0 ∧ ∀ i<j,cmp a (branch i)=0 := by
  rcases scanAboveSpec cmp branch a (b+1) with ⟨hz,hzero⟩|⟨j,hjb,he,hpos,hprior⟩
  · exact False.elim (h (hzero b (by omega)))
  · dsimp only
    rw [he,runPred]
    exact ⟨by omega,hpos,hprior⟩

#print axioms scanAboveLeast
#print axioms leastAboveTerm
#print axioms leastAboveRep
end NativeLongAsk.IterativeCollapseTerms

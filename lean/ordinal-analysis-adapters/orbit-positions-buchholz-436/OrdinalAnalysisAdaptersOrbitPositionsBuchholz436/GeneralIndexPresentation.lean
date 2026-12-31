import OrdinalAnalysisAdaptersOrbitPositionsBuchholz436.GeneralRawExact
import OrdinalAnalysisAdaptersOrbitPositionsBuchholz436.OmegaOrbitHeight
set_option autoImplicit false
set_option linter.unusedSimpArgs false
namespace NativeLongAsk.OrderSemantic.OrbitPosition
open Aperture.Bridge Aperture.Code Aperture.Batch ClassicalBuchholz.GeneralNumeric
open ParameterFreeReaders.Buchholz (code uncode code_uncode uncode_code)
open scoped Classical

def paddedPresentation {I : Index} (e : Encoding I) (p : PR 2) (v : PR 1)
    (ve : ∀ n, unary v n=1 ↔ I.valid n=true)
    (ce : ∀ a b,I.valid a=true→I.valid b=true→(test p a b=1 ↔ I.before a b=true)) :
    PRIndexPresentation I where
  cmp:=pad p v
  valid:=v
  validExact:=ve
  compareExact a b ha hb:=by rw [padEval,ite_eq_left ((ve _).mpr ha),ite_eq_left ((ve _).mpr hb),ce a b ha hb]
  cmpIrrefl a h:=by
    rw [padEval] at h
    by_cases ha : I.valid a=true
    · rw [ite_eq_left ((ve _).mpr ha),ite_eq_left ((ve _).mpr ha),ce a a ha ha] at h
      exact Key.irrefl _ ((e.exactOrder a a ha ha).mpr h)
    · have hv : unary v a≠1:=fun hh=>ha ((ve a).mp hh)
      simp [hv] at h

def omegaPresentation : PRIndexPresentation omegaIndex :=
  paddedPresentation (orbitEncoding (fun _=>oneEncoding)) omegaRawCmp omegaValid
    (fun n=>by
      rw [omegaValidEval]
      by_cases h : n=0
      · simp [omegaIndex,orbitIndex,h]
      · simp only [omegaIndex,orbitIndex,h,ite_false]
        rw [Bool.and_eq_true,Bool.or_eq_true]
        simp only [oneIndex,decide_eq_true_eq]
        by_cases h1 : (decode (n-1)).2≤1 <;> by_cases h2 : (decode (n-1)).1=0 <;>
          by_cases h3 : (decode (n-1)).2=0 <;> simp [h1,h2,h3])
    (fun a b _ _=>by
      rw [omegaRawCmpEval]
      by_cases ha:a=0 <;> by_cases hb:b=0
      · simp [ha,hb,omegaIndex,orbitIndex]
      · simp [ha,hb,omegaIndex,orbitIndex]
      · simp [ha,hb,omegaIndex,orbitIndex]
      · simp only [ha,hb,ite_false,omegaIndex,orbitIndex]
        by_cases h1 : (decode (a-1)).1<(decode (b-1)).1
        · simp [h1]
        · by_cases h2 : (decode (a-1)).1=(decode (b-1)).1
          · simp [h1,h2,oneIndex]
          · simp [h1,h2])

theorem rawCountableExact {I : Index} (t : RawTerm) :
    unary (ClassicalBuchholz.GeneralNumeric.rawCountable I.bottom) (code t)=1 ↔ countable I t=true := by
  rw [rawCountableEval]
  cases t <;> simp [ParameterFreeReaders.Buchholz.code,countable,decoded]

def collapsePresentation {I : Index} (e : Encoding I) (P : PRIndexPresentation I) :
    PRIndexPresentation (collapseIndex I) :=
  paddedPresentation (collapseEncoding e) (collapsedRawCmp P.cmp)
    (collapsedValid P.cmp P.valid I.bottom)
    (fun n=>by
      rw [collapsedValidEval]
      by_cases h : n=0
      · simp [collapseIndex,h]
      · simp only [collapseIndex,h,ite_false,Bool.and_eq_true]
        rw [←legalPR_raw P e (n-1)]
        by_cases hL : unary (legalPR P.cmp P.valid) (n-1)=1
        · rw [ite_eq_left hL]
          have hcc := rawCountableExact (I:=I) (uncode (n-1))
          rw [code_uncode] at hcc
          simpa only [hL,true_and] using hcc
        · simp [hL])
    (fun a b ha hb=>by
      rw [collapsedRawCmpEval]
      by_cases h : a=0 <;> by_cases h' : b=0
      · simp [h,h',collapseIndex]
      · simp [h,h',collapseIndex]
      · simp [h,h',collapseIndex]
      · simp only [h,h',ite_false,collapseIndex]
        rw [comparePRExact,beforeCode]
        have ha' : rawLabels I (uncode (a-1)) := collapseValid (show (collapseIndex I).valid ((a-1)+1)=true by rwa [Nat.sub_add_cancel (by omega)])
        have hb' : rawLabels I (uncode (b-1)) := collapseValid (show (collapseIndex I).valid ((b-1)+1)=true by rwa [Nat.sub_add_cancel (by omega)])
        rw [before_raw P _ _ ha' hb']
        cases rawBefore I (uncode (a-1)) (uncode (b-1)) <;> simp)

def prependPresentation {I : Index} (e : Encoding I) (P : PRIndexPresentation I) :
    PRIndexPresentation (prependIndex I) :=
  paddedPresentation (sumEncoding oneEncoding e) (prependRawCmp P.cmp)
    (prependValid P.valid I.bottom)
    (fun n=>by
      rw [prependValidEval]
      by_cases h : (decode n).1=0
      · simp [h,prependIndex,sumIndex,oneIndex]
      · by_cases h1 : (decode n).1=1
        · by_cases hb : (decode n).2=I.bottom
          · simp [h,h1,hb,prependIndex,sumIndex]
          · simp [h,h1,hb,prependIndex,sumIndex,P.validExact]
        · simp [h,h1,prependIndex,sumIndex])
    (fun a b ha hb=>by
      rw [prependRawCmpEval]
      rcases sumValidCases ha with ⟨ha0,ha⟩|⟨ha1,ha,_⟩ <;>
        rcases sumValidCases hb with ⟨hb0,hb⟩|⟨hb1,hb,_⟩
      · simp [ha0,hb0,prependIndex,sumIndex,oneIndex]
      · simp [ha0,hb1,prependIndex,sumIndex]
      · simp [ha1,hb0,prependIndex,sumIndex]
      · simp [ha1,hb1,prependIndex,sumIndex,P.compareExact _ _ ha hb])

#print axioms omegaPresentation
#print axioms collapsePresentation
#print axioms prependPresentation
end NativeLongAsk.OrderSemantic.OrbitPosition

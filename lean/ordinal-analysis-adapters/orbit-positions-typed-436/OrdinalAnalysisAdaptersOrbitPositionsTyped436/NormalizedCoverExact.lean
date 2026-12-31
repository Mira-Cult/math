import OrdinalAnalysisAdaptersOrbitPositionsTyped436.NormalizedCoverSemantics
import OrdinalAnalysisAdaptersOrbitPositions436.ExplicitNumericCover
import OrdinalAnalysisAdaptersOrbitPositions436.IterativeNormalization
set_option autoImplicit false
namespace NativeLongAsk.OrderSemantic.OrbitPosition
open NativeLongAsk.IterativeCollapseTerms
open ParameterFreeReaders.Buchholz (code uncode uncode_code)
open Aperture.Bridge Aperture.Code

def typedRawCmp (I : Index) (x y : Nat) : Nat := (rawBeforeNum I.before x y).toNat
def typedRawBranch {I : Index} (C : CoherentTags I) (a : RawTerm) (n : Nat) : Nat :=
  code (branch C a (.num n))
def typedRawCover {I : Index} (C : CoherentTags I) (q : Nat→Nat→Nat) (a : RawTerm) (n : Nat) : Nat :=
  numericCoverBound C q a (uncode n)

theorem typedRawCmpTrue (I : Index) (a b : RawTerm) :
    typedRawCmp I (code a) (code b)≠0 ↔ rawBefore I a b=true := by
  unfold typedRawCmp
  rw [rawBeforeNumExact]
  cases rawBefore I a b <;> simp

theorem targetMaxExact {I : Index} (e : Encoding I) {a b d : RawTerm} (ha : rawLabels I a)
    (hb : rawLabels I b) (hd : rawLabels I d) :
    rawBefore I (if rawBefore I a b then b else a) d=true ↔
      rawBefore I a d=true ∧ rawBefore I b d=true := by
  cases h:rawBefore I a b
  · have hba : RawLe I b a := by
      rcases rawTri e ha hb with h'|h'|h'
      · rw [h] at h'; contradiction
      · exact .inl h'.symm
      · exact .inr h'
    simp only [Bool.false_eq_true,ite_false]
    exact ⟨fun hd'=>⟨hd',rawLeLt e hb ha hd hba hd'⟩,fun p=>p.1⟩
  · simp only [ite_true]
    exact ⟨fun hd'=>⟨rawTrans e ha hb hd h hd',hd'⟩,fun p=>p.2⟩

theorem leastBoundExact {I : Index} (C : CoherentTags I) (e : Encoding I)
    (S : ImmediateSuccessors C) (q : Nat→Nat→Nat) (hq : HasTagCover C q)
    (a : RawTerm) (ha : rawLegal I a=true) (hd : domain C a=.numeric) (i j : Nat) :
    let mb:=typedRawBranch C a
    let old:=mb i
    let new:=mb j
    let target:=if typedRawCmp I old new=0 then old else new
    unary pred (scanAbove (typedRawCmp I) mb target
      (typedRawCover C q a target+1))=leastAbove C e S a ha hd (i,j) := by
  let x:=branch C a (.num i)
  let y:=branch C a (.num j)
  let t:=if rawBefore I x y then y else x
  have hx:rawLegal I x=true:=legalBranch C e a ha (.num i) (by rw [hd];trivial) trivial
  have hy:rawLegal I y=true:=legalBranch C e a ha (.num j) (by rw [hd];trivial) trivial
  have hlx:=rawLegalLabels _ hx
  have hly:=rawLegalLabels _ hy
  have xlt:rawBefore I x a=true:=branchStrict C e a (rawLegalLabels _ ha) (.num i) (by rw [hd];trivial)
  have ylt:rawBefore I y a=true:=branchStrict C e a (rawLegalLabels _ ha) (.num j) (by rw [hd];trivial)
  have ht:rawLegal I t=true:=by dsimp [t];split <;> assumption
  have hta:rawBefore I t a=true:=by dsimp [t];split <;> assumption
  have htarget:(if typedRawCmp I (code x) (code y)=0 then code x else code y)=code t:=by
    unfold t
    by_cases h:rawBefore I x y=true
    · have hn:typedRawCmp I (code x) (code y)≠0:=(typedRawCmpTrue I x y).mpr h
      simp [h,hn]
    · have he:typedRawCmp I (code x) (code y)=0:=by
        by_contra hn;exact h ((typedRawCmpTrue I x y).mp hn)
      have hb:rawBefore I x y=false:=Bool.eq_false_iff.mpr h
      simp [he,hb]
  change unary pred (scanAbove (typedRawCmp I) (typedRawBranch C a)
    (if typedRawCmp I (code x) (code y)=0 then code x else code y)
    (typedRawCover C q a (if typedRawCmp I (code x) (code y)=0 then code x else code y)+1))=_
  rw [htarget]
  let b:=numericCoverBound C q a t
  have eqb:typedRawCover C q a (code t)=b:=by simp [typedRawCover,b,uncode_code]
  rw [eqb]
  have hbound:typedRawCmp I (code t) (typedRawBranch C a b)≠0:=
    (typedRawCmpTrue I t _).mpr (numericCoverBoundExact C e S q hq a (rawLegalLabels _ ha) hd t ht hta)
  have hspec:=scanAboveLeast (typedRawCmp I) (typedRawBranch C a) (code t) b hbound
  let z:=unary pred (scanAbove (typedRawCmp I) (typedRawBranch C a) (code t) (b+1))
  change z=_
  have eq (k : Nat) : typedRawCmp I (code t) (typedRawBranch C a k)≠0 ↔ pairAbove C a (i,j) k=true := by
    rw [typedRawBranch,typedRawCmpTrue]
    have hz:=rawLegalLabels _ (legalBranch C e a ha (.num k) (by rw [hd];trivial) trivial)
    rw [show t=if rawBefore I x y then y else x from rfl,targetMaxExact e hlx hly hz]
    simp [pairAbove,x,y]
  apply Nat.le_antisymm
  · by_contra hn
    have hlt:leastAbove C e S a ha hd (i,j)<z:=by omega
    exact ((eq _).mpr (leastAboveSpec C e S a ha hd (i,j))) (hspec.2.2 _ hlt)
  · exact Nat.find_min' _ ((eq z).mp hspec.2.1)

theorem normalizeIndexExact {I : Index} (C : CoherentTags I) (e : Encoding I)
    (S : ImmediateSuccessors C) (q : Nat→Nat→Nat) (hq : HasTagCover C q)
    (a : RawTerm) (ha : rawLegal I a=true) (hd : domain C a=.numeric) (n : Nat) :
    normalizeIndex (typedRawCmp I) (typedRawBranch C a) (typedRawCover C q a) n =
      normalizedIndex C e S a ha hd n := by
  induction n with
  | zero=>rfl
  | succ n ih=>
    rw [normalizeIndex,ih]
    exact leastBoundExact C e S q hq a ha hd (normalizedIndex C e S a ha hd n) (n+1)

#print axioms leastBoundExact
#print axioms normalizeIndexExact
end NativeLongAsk.OrderSemantic.OrbitPosition

import OrdinalAnalysisAdaptersOrbitPositionsTyped436.CanonicalDecoration
import OrdinalAnalysisAdaptersOrbitPositionsTyped436.ExactNormalizedLookup
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace NativeLongAsk.IterativeCollapseTerms
open NativeLongAsk.OrderSemantic.OrbitPosition
open ParameterFreeReaders.Buchholz (code uncode code_uncode uncode_code)

def collapseCover {I : Index} (C : CoherentTags I) (q : Nat→Nat→Nat) (n j : Nat) : Nat :=
  if n=0 then j else numericCoverBound C q (uncode (n-1)) (uncode (j-1))

theorem collapseCoverStrict {I : Index} (C : CoherentTags I) (e : Encoding I) (S : ImmediateSuccessors C)
    (G : GreatestTag I) (q : Nat→Nat→Nat) (hq : HasTagCover C q) :
    HasTagCover (collapseCoherent C e S G) (collapseCover C q) := by
  intro i f hi hkind j hj hlt
  rcases collapseValidCases i hi with rfl|⟨a,ha,hc,he⟩
  · change collapseKind C e S 0=.limit f at hkind
    rw [collapseKindTop] at hkind
    cases hkind
    have hj0:j≠0:=fun eq=>by subst j;simp [collapseIndex] at hlt
    simpa [collapseCover] using topSequenceCodeCover G j hj hj0
  · subst i
    change collapseKind C e S (code a+1)=.limit f at hkind
    have hn:a≠.zero:=fun eq=>by subst a;rw [collapseKindZero] at hkind;cases hkind
    rcases properCountableDomain C e a ha hc hn with hs|hd
    · rw [collapseKindSucc C e S a ha hs] at hkind;cases hkind
    · rw [collapseKindNumeric C e S a ha hd] at hkind
      cases hkind
      rcases collapseValidCases j hj with rfl|⟨d,hdL,hdc,eq⟩
      · simp [collapseIndex] at hlt
      · subst j
        rw [collapseCodeBefore] at hlt
        let k:=numericCoverBound C q a d
        have h:=numericCoverBoundExact C e S q hq a (rawLegalLabels _ ha) hd d hdL hlt
        have hdom:=normalizedRawDominates C e S a ha hd k
        have hstrict:=rawLtLe e (rawLegalLabels _ hdL)
          (branchLabels C a (rawLegalLabels _ ha) (.num k) (by rw [hd];trivial))
          (rawLegalLabels _ (normalizedLegal C e S a ha hd k)) h hdom
        simp only [collapseCover,Nat.add_one_ne_zero,ite_false,Nat.add_sub_cancel,uncode_code]
        rw [collapseCodeBefore]
        exact hstrict

theorem canonicalDecorationMatches {I : Index} (C : CoherentTags I) (e : Encoding I)
    (S : ImmediateSuccessors C) (G : GreatestTag I) (q : Nat→Nat→Nat) (wf : WellFounded (@countableBefore I))
    (a : CountablePosition I) :
    DescriptorMatches (collapseCoherent C e S G) (collapseCover C q) (code a.val+1)
      (canonicalDecoration C e S q wf a) := by
  refine ⟨canonicalDecorationTag C e S q wf a,?_⟩
  change match collapseKind C e S (code a.val+1) with
    | .zero=>(canonicalDecoration C e S q wf a).kindCode=0
    | .succ μ=>(canonicalDecoration C e S q wf a).kindCode=1 ∧
      (canonicalDecoration C e S q wf a).prevCode=μ
    | .limit f=>(canonicalDecoration C e S q wf a).kindCode=2 ∧
      (canonicalDecoration C e S q wf a).childCode=f ∧
      (canonicalDecoration C e S q wf a).coverCode=collapseCover C q (code a.val+1)
  by_cases hz:a.val=.zero
  · rw [canonicalDecorationZero C e S q wf a hz,hz,collapseKindZero]
    rfl
  · rcases properCountableDomain C e a.val a.property.1 a.property.2 hz with hs|hn
    · rw [canonicalDecorationSucc C e S q wf a hs,collapseKindSucc C e S a.val a.property.1 hs]
      refine ⟨rfl,?_⟩
      change (canonicalDecoration C e S q wf (succPosition C e a hs)).tag=_
      rw [canonicalDecorationTag]
      rfl
    · rw [canonicalDecorationNum C e S q wf a hn,collapseKindNumeric C e S a.val a.property.1 hn]
      refine ⟨rfl,?_,?_⟩
      · funext n
        change (canonicalDecoration C e S q wf (numPosition C e S a hn n)).tag=_
        rw [canonicalDecorationTag]
        rfl
      · funext j
        simp [Decorated.coverCode,collapseCover,uncode_code]

def topPosition {I : Index} (C : CoherentTags I) (e : Encoding I) (G : GreatestTag I) (n : Nat) : CountablePosition I :=
  ⟨topChild I n,topChildLegal C e G n,topChildCountable I n⟩

noncomputable def canonicalTopDecoration {I : Index} (C : CoherentTags I) (e : Encoding I)
    (S : ImmediateSuccessors C) (G : GreatestTag I) (q : Nat→Nat→Nat) (wf : WellFounded (@countableBefore I)) :
    Decorated :=
  .limit 0 id (fun n=>canonicalDecoration C e S q wf (topPosition C e G n))

theorem canonicalTopMatches {I : Index} (C : CoherentTags I) (e : Encoding I)
    (S : ImmediateSuccessors C) (G : GreatestTag I) (q : Nat→Nat→Nat) (wf : WellFounded (@countableBefore I)) :
    DescriptorMatches (collapseCoherent C e S G) (collapseCover C q) 0
      (canonicalTopDecoration C e S G q wf) := by
  refine ⟨rfl,?_⟩
  change match collapseKind C e S 0 with
    | .zero=>(canonicalTopDecoration C e S G q wf).kindCode=0
    | .succ μ=>(canonicalTopDecoration C e S G q wf).kindCode=1 ∧ (canonicalTopDecoration C e S G q wf).prevCode=μ
    | .limit f=>(canonicalTopDecoration C e S G q wf).kindCode=2 ∧ (canonicalTopDecoration C e S G q wf).childCode=f ∧
      (canonicalTopDecoration C e S G q wf).coverCode=collapseCover C q 0
  rw [collapseKindTop]
  refine ⟨rfl,?_,?_⟩
  · funext n
    change (canonicalDecoration C e S q wf (topPosition C e G n)).tag=_
    rw [canonicalDecorationTag]
    rfl
  · funext j
    simp [canonicalTopDecoration,Decorated.coverCode,collapseCover]

#print axioms collapseCoverStrict
#print axioms canonicalDecorationMatches
#print axioms canonicalTopMatches
end NativeLongAsk.IterativeCollapseTerms

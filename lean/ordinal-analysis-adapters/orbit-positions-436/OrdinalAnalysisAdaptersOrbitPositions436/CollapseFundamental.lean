import OrdinalAnalysisAdaptersOrbitPositions436.CollapseCoherentEffective
import OrdinalAnalysisAdaptersOrbitPositions436.PositionCapabilities
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 900000
namespace NativeLongAsk.OrderSemantic.OrbitPosition
open OrdinalAnalysis
open ParameterFreeReaders.Buchholz (code)

theorem topChildIncreasing {I:Index}(C:CoherentTags I)(e:Encoding I)(G:GreatestTag I)
    {m n:Nat}(h:m<n):rawBefore I (topChild I m) (topChild I n)=true:=by
  induction n generalizing m with
  | zero=>omega
  | succ n ih=>
    by_cases q:m=n
    · subst m;exact topChildStrict I n
    · have hm:m<n:=by omega
      exact rawTrans e (rawLegalLabels _ (topChildLegal C e G m))
        (rawLegalLabels _ (topChildLegal C e G n))
        (rawLegalLabels _ (topChildLegal C e G (n+1)))
        (ih hm) (topChildStrict I n)

theorem collapseLimitIncreasing {I:Index}(C:CoherentTags I)(e:Encoding I)
    (S:ImmediateSuccessors C)(G:GreatestTag I)
    (a:Nat)(ha:(collapseIndex I).valid a=true){f:Nat→Nat}
    (h:(collapseCoherent C e S G).kind a=.limit f){m n:Nat}(hm:m<n):
    (collapseIndex I).before (f m) (f n)=true:=by
  change collapseKind C e S a=.limit f at h
  rcases collapseValidCases a ha with rfl|⟨a,haL,hc,rfl⟩
  · rw [collapseKindTop] at h
    cases h
    change (collapseIndex I).before (code (topChild I m)+1) (code (topChild I n)+1)=true
    rw [collapseCodeBefore]
    exact topChildIncreasing C e G hm
  · by_cases hz:a=.zero
    · subst a;rw [collapseKindZero] at h;cases h
    · rcases properCountableDomain C e a haL hc hz with hd|hd
      · rw [collapseKindSucc C e S a haL hd] at h;cases h
      · rw [collapseKindNumeric C e S a haL hd] at h
        cases h
        rw [collapseCodeBefore]
        exact normalizedIncreasing C e S a haL hd hm

def tagLimit {I:Index}(C:CoherentTags I)(a:(indexOrder I).Carrier):Prop:=
  ∃ f,C.kind a.val=.limit f

noncomputable def tagSequence {I:Index}(C:CoherentTags I)(a:(indexOrder I).Carrier)
    (n:Nat):(indexOrder I).Carrier:=
  match h:C.kind a.val with
  | .limit f=>⟨f n,(C.limitValid _ _ a.property h n).1⟩
  | _=>a

theorem tagSequenceValue {I:Index}(C:CoherentTags I)(a:(indexOrder I).Carrier)
    (n:Nat){f:Nat→Nat}(h:C.kind a.val=.limit f):
    (tagSequence C a n).val=f n:=by
  unfold tagSequence
  split <;>simp_all

/-- Actual choice-free-on-a-supplied-index fundamental sequence
dictionary. The target comparison is the original collapse comparator,
and every limit uses its computed increasing/cofinal sequence. -/
noncomputable def collapseFundamentalSequences {I:Index}(C:CoherentTags I)(e:Encoding I)
    (S:ImmediateSuccessors C)(G:GreatestTag I):
    Capability.Notation.FundamentalSequence (indexOrder (collapseIndex I))
      (tagLimit (collapseCoherent C e S G)) where
  sequence:=tagSequence (collapseCoherent C e S G)
  below:=by
    intro a n ⟨f,h⟩
    change (collapseIndex I).before (tagSequence (collapseCoherent C e S G) a n).val a.val=true
    rw [tagSequenceValue _ _ _ h]
    exact ((collapseCoherent C e S G).limitValid _ _ a.property h n).2
  increasing:=by
    intro a m n ⟨f,h⟩ hm
    change (collapseIndex I).before (tagSequence (collapseCoherent C e S G) a m).val
      (tagSequence (collapseCoherent C e S G) a n).val=true
    rw [tagSequenceValue _ _ _ h,tagSequenceValue _ _ _ h]
    exact collapseLimitIncreasing C e S G _ a.property h hm
  cofinal:=by
    intro a b ⟨f,h⟩ hb
    obtain ⟨n,hn⟩:=(collapseCoherent C e S G).limitCover _ _ a.property h _ b.property hb
    refine ⟨n,.inr ?_⟩
    change (collapseIndex I).before b.val (tagSequence (collapseCoherent C e S G) a n).val=true
    rw [tagSequenceValue _ _ _ h]
    exact hn

theorem collapseFundamentalComputable {I:Index}(C:CoherentTags I)(e:Encoding I)
    (S:ImmediateSuccessors C)(G:GreatestTag I)(R:RecursiveIndex I)(rc:RecursiveTagChildren C)
    (a:(indexOrder (collapseIndex I)).Carrier)(h:tagLimit (collapseCoherent C e S G) a):
    Computable (fun n=>(collapseFundamentalSequences C e S G).sequence a n |>.val):=by
  obtain ⟨f,h⟩:=h
  apply ((collapseRecursiveChildren C e S G R rc).limitComp a.val f h).of_eq
  intro n
  exact (tagSequenceValue _ _ _ h).symm

#print axioms collapseFundamentalSequences
#print axioms collapseFundamentalComputable
end NativeLongAsk.OrderSemantic.OrbitPosition

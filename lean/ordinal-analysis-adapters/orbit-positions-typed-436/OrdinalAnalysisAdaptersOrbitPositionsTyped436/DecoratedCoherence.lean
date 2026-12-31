import OrdinalAnalysisAdaptersOrbitPositionsTyped436.CanonicalDecorationCover
import OrdinalAnalysisAdaptersOrbitPositionsTyped436.RawDomainSyntax
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace NativeLongAsk.IterativeCollapseTerms
open NativeLongAsk.OrderSemantic.OrbitPosition
open ParameterFreeReaders.Buchholz (code uncode uncode_code)
open NativeQuery.NativeSelectedSemantics

/-- Complete recursive source tree agreement, including its numerical
strict-cover callback and all children. -/
inductive DecoratedCoherent {I : Index} (C : CoherentTags I) (q : Nat→Nat→Nat) : Nat→Decorated→Prop
  | leaf (i : Nat) (hi : I.valid i=true) (h : C.kind i=.zero) :
      DecoratedCoherent C q i (.leaf i)
  | succ (i μ : Nat) (d : Decorated) (hi : I.valid i=true) (h : C.kind i=.succ μ)
      (hc : DecoratedCoherent C q μ d) :
      DecoratedCoherent C q i (.succ i d)
  | limit (i : Nat) (f : Nat→Nat) (ds : Nat→Decorated) (hi : I.valid i=true) (h : C.kind i=.limit f)
      (hc : ∀ n,DecoratedCoherent C q (f n) (ds n)) :
      DecoratedCoherent C q i (.limit i (q i) ds)

theorem DecoratedCoherent.tag {I : Index} {C : CoherentTags I} {q : Nat→Nat→Nat} {i : Nat} {d : Decorated}
    (h : DecoratedCoherent C q i d) : d.tag=i := by cases h <;> rfl
theorem DecoratedCoherent.valid {I : Index} {C : CoherentTags I} {q : Nat→Nat→Nat} {i : Nat} {d : Decorated}
    (h : DecoratedCoherent C q i d) : I.valid i=true := by cases h <;> assumption

theorem DecoratedCoherent.descriptor {I : Index} {C : CoherentTags I} {q : Nat→Nat→Nat} {i : Nat} {d : Decorated}
    (r : DecoratedCoherent C q i d) : DescriptorMatches C q i d := by
  refine ⟨r.tag,?_⟩
  cases r with
  | leaf i hi h=>rw [h];rfl
  | succ i μ d hi h hc=>
    rw [h]
    exact ⟨rfl,hc.tag⟩
  | limit i f ds hi h hc=>
    rw [h]
    exact ⟨rfl,funext (fun n=>(hc n).tag),rfl⟩

def childChoice (d : Decorated) (j : Nat) : Option Decorated :=
  match d with
  | .leaf _=>none
  | .succ _ d=>some d
  | .limit _ f ds=>some (ds (f j))

theorem DecoratedCoherent.childChoice {I : Index} {C : CoherentTags I} {q : Nat→Nat→Nat} {i : Nat} {d : Decorated}
    (e : Encoding I) (S : ImmediateSuccessors C) (hq : HasTagCover C q)
    (r : DecoratedCoherent C q i d) (j : Nat) (hj : I.valid j=true) (hlt : I.before j i=true) :
    ∃ t,childChoice d j=some t ∧ DecoratedCoherent C q t.tag t ∧
      I.before t.tag i=true ∧ TagLe I j t.tag := by
  cases r with
  | leaf i hi h=>
    have eq:=C.zeroExact i hi h
    subst i
    rcases C.min j hj with rfl|q
    · exact False.elim (tagIrrefl e C.bottomValid hlt)
    · exact False.elim (tagAsymm e C.bottomValid hj q hlt)
  | succ i μ d hi h hc=>
    refine ⟨d,rfl,?_,?_,?_⟩
    · rw [hc.tag];exact hc
    · rw [hc.tag];exact (C.succValid i μ hi h).2
    · rw [hc.tag];exact S.cover i μ hi h j hj hlt
  | limit i f ds hi h hc=>
    let t:=ds (q i j)
    have ht:=hc (q i j)
    refine ⟨t,rfl,?_,?_,?_⟩
    · rw [show t.tag=f (q i j) from ht.tag];exact ht
    · rw [show t.tag=f (q i j) from ht.tag];exact (C.limitValid i f hi h (q i j)).2
    · rw [show t.tag=f (q i j) from ht.tag];exact .inr (hq i f hi h j hj hlt)

/-- Exact operational complete index input. Only valid tags must have
a coherent tree; no invalid-code lookup assumption. -/
def IndexTreeRep {I : Index} (C : CoherentTags I) (q : Nat→Nat→Nat) (g : Nat) (idx : Term) : Prop :=
  ∀ i,I.valid i=true→∀ t,NumRep i t→∃ d,DecoratedCoherent C q i d ∧ JRep g d (.app idx t)

theorem indexTreeDescriptor {I : Index} {C : CoherentTags I} {q : Nat→Nat→Nat} {g : Nat} {idx : Term}
    (r : IndexTreeRep C q g idx) : IndexDescRep C q g idx := by
  intro i hi t ht
  obtain ⟨d,hc,hr⟩:=r i hi t ht
  exact ⟨d,hc.descriptor,rawTagDescriptorRep g _ d hr⟩

theorem canonicalDecorationCoherent {I : Index} (C : CoherentTags I) (e : Encoding I)
    (S : ImmediateSuccessors C) (G : GreatestTag I) (q : Nat→Nat→Nat) (wf : WellFounded (@countableBefore I))
    (a : CountablePosition I) :
    DecoratedCoherent (collapseCoherent C e S G) (collapseCover C q) (code a.val+1)
      (canonicalDecoration C e S q wf a) := by
  induction a using wf.induction with
  | h a ih=>
    have ha:=collapseCodeValid a.val a.property.1 a.property.2
    by_cases hz:a.val=.zero
    · rw [canonicalDecorationZero C e S q wf a hz]
      refine .leaf _ ha ?_
      change collapseKind C e S (code a.val+1)=.zero
      rw [hz,collapseKindZero]
    · rcases properCountableDomain C e a.val a.property.1 a.property.2 hz with hs|hn
      · rw [canonicalDecorationSucc C e S q wf a hs]
        refine .succ _ _ _ ha ?_ (ih (succPosition C e a hs) (succPositionBefore C e a hs))
        exact collapseKindSucc C e S a.val a.property.1 hs
      · rw [canonicalDecorationNum C e S q wf a hn]
        have eq : collapseCover C q (code a.val+1)=fun l=>numericCoverBound C q a.val (uncode (l-1)) := by
          funext j;simp [collapseCover,uncode_code]
        rw [←eq]
        refine .limit _ _ _ ha ?_ (fun n=>ih (numPosition C e S a hn n) (numPositionBefore C e S a hn n))
        exact collapseKindNumeric C e S a.val a.property.1 hn

theorem canonicalTopCoherent {I : Index} (C : CoherentTags I) (e : Encoding I)
    (S : ImmediateSuccessors C) (G : GreatestTag I) (q : Nat→Nat→Nat) (wf : WellFounded (@countableBefore I)) :
    DecoratedCoherent (collapseCoherent C e S G) (collapseCover C q) 0
      (canonicalTopDecoration C e S G q wf) := by
  have eq:collapseCover C q 0=id:=by funext j;simp [collapseCover]
  unfold canonicalTopDecoration
  rw [←eq]
  refine .limit _ _ _ rfl (collapseKindTop C e S) ?_
  intro n
  exact canonicalDecorationCoherent C e S G q wf (topPosition C e G n)

#print axioms DecoratedCoherent.childChoice
#print axioms canonicalDecorationCoherent
#print axioms canonicalTopCoherent
end NativeLongAsk.IterativeCollapseTerms

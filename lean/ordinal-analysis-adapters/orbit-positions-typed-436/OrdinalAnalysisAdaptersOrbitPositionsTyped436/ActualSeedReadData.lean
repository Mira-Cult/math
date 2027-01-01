import OrdinalAnalysisAdaptersOrbitPositionsTyped436.SelectedSeedRep
import OrdinalAnalysisAdaptersOrbitPositionsTyped436.ActualOccurrenceRoster
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false
namespace NativeLongAsk.IterativeCollapseTerms
open NativeLongAsk.OrderSemantic.OrbitPosition
open IterativeCollapseTypes NativeLazyReceipt NativeQuery.NativeSelectedSemantics Abstract
variable {I : Index} (C : CoherentTags I) (q : Nat→Nat→Nat) (g : Nat) (R : Nat→Nat→Nat)
variable (e : Encoding I) (S : ImmediateSuccessors C) (hq : HasTagCover C q)
local notation "sys" => actualOccurrences C q g R e S hq

/-- Recover the real stored seed, with all saved-child provenance. -/
theorem actualSeedOriginGeneral {i : Nat} {d : Decorated} (hco : DecoratedCoherent C q i d)
    (m child : Term) (ho : OccurrenceAt g (validNumeral I) R d m child) :
    ∃ seed, NodeSeedOrigin g d.tag (validNumeral I) R m child seed ∧
      SeedRootShape C sys ⟨d,hco.tag.symm ▸ hco,m,child,ho⟩ seed := by
  cases hco with
  | leaf a ha h =>
    refine ⟨rawLSucc rawLZero,ho.2.2,?_⟩
    refine ⟨fun _=>rfl,?_,?_⟩
    · intro b hb; change C.kind i=.succ b at hb; rw [h] at hb; contradiction
    · intro f hf; change C.kind i=.limit f at hf; rw [h] at hf; contradiction
  | succ a b d ha h hc =>
    obtain ⟨u,hs,hr,hchildren⟩:=ho.2.2
    refine ⟨rawChildHighIdentity u,hs,?_⟩
    refine ⟨?_,?_,?_⟩
    · intro hz; change C.kind i=.zero at hz; rw [h] at hz; contradiction
    · intro b' hb'
      change C.kind i=.succ b' at hb'
      have eq:b=b':=by rw [h] at hb'; injection hb'
      subst b'
      obtain ⟨m',c',run,orig⟩:=hr.actual
      have hc':DecoratedCoherent C q d.tag d:=by rw [hc.tag];exact hc
      let p:ActualOccurrence C q g R:=⟨d,hc',m',c',orig⟩
      refine ⟨u,p,?_,run,?_,rfl⟩
      · apply Subtype.ext; exact hc.tag
      · have ht:=taggedChildTag (IndexPackage.prefix run orig.2.1).tagged
        change NumRep b (rawChildTag u)
        simpa [hc.tag] using ht
    · intro f hf; change C.kind i=.limit f at hf; rw [h] at hf; contradiction
  | limit a f ds ha h hc =>
    obtain ⟨cs,hs,hr,hchildren⟩:=ho.2.2
    refine ⟨rawLNum (rawSeedChildren cs),hs,?_⟩
    refine ⟨?_,?_,?_⟩
    · intro hz; change C.kind i=.zero at hz; rw [h] at hz; contradiction
    · intro b hb; change C.kind i=.succ b at hb; rw [h] at hb; contradiction
    · intro f' hf
      change C.kind i=.limit f' at hf
      have eq:f=f':=by rw [h] at hf; injection hf
      subst f'
      refine ⟨cs,rfl,?_⟩
      intro n k hk
      obtain ⟨m',c',run,orig⟩:=(hr n k hk).actual
      have hc':DecoratedCoherent C q (ds n).tag (ds n):=by rw [(hc n).tag];exact hc n
      let p:ActualOccurrence C q g R:=⟨ds n,hc',m',c',orig⟩
      refine ⟨p,?_,run,?_⟩
      · apply Subtype.ext; exact (hc n).tag
      · have ht:=taggedChildTag (IndexPackage.prefix run orig.2.1).tagged
        change NumRep (f n) (rawChildTag (.app cs k))
        simpa [(hc n).tag] using ht

theorem actualSeedOrigin (o : ActualOccurrence C q g R) :
    ∃ seed, NodeSeedOrigin g o.d.tag (validNumeral I) R o.m o.childTerm seed ∧ SeedRootShape C sys o seed := by
  exact actualSeedOriginGeneral C q g R e S hq o.coherent o.m o.childTerm o.actual

noncomputable def actualSeedReadData (agree : ∀ i j,I.valid i=true→I.valid j=true→R i j=beforeNumeral I i j)
    (o : ActualOccurrence C q g R) : SeedReadData C sys o := by
  let seed:=Classical.choose (actualSeedOrigin C q g R e S hq o)
  have spec:=Classical.choose_spec (actualSeedOrigin C q g R e S hq o)
  refine ⟨seed,spec.2,?_,?_⟩
  · intro k hk
    obtain ⟨v,ev,hv,run⟩:=spec.1.read o.d.tag k hk
    have he:=containsNumeralAt R agree o.tag.property o.tag.property (.inl rfl)
    change containsValue (validNumeral I) R o.d.tag o.d.tag=1 at he
    simp only [he,show (1:Nat)≠0 by decide,ite_false,ite_true] at run
    exact run
  · intro b hb k hk
    obtain ⟨v,ev,hv,run⟩:=spec.1.read b.val k hk
    have he:=containsNumeralAt R agree b.property o.tag.property (.inr hb)
    change containsValue (validNumeral I) R o.d.tag b.val=1 at he
    have ne:b.val≠o.d.tag:=by
      intro neq
      change I.before b.val o.d.tag=true at hb
      rw [neq] at hb
      exact tagIrrefl e o.tag.property hb
    simp only [he,show (1:Nat)≠0 by decide,ne,ite_false] at run
    refine ⟨v,ev,hv,silentTrans run ?_⟩
    exact silentAppL (silentSpec (actualChildSelected e S hq o b hb v ⟨v,.refl _,hv⟩) L) _

#print axioms actualSeedOrigin
#print axioms actualSeedReadData
end NativeLongAsk.IterativeCollapseTerms

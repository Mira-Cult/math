import DynamicFiniteReaderRank
import OrdinalAnalysisAdaptersAggregateRealizerMathlib436.DynamicFiniteReaderComputable
import OrdinalAnalysisAdaptersAggregateRealizerMathlib436.FiniteRankMajorantAdapter
set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 300000
namespace OrdinalAnalysis.Continuation
open Nat.Partrec (Code)
open ReturnTree Ordinal Aperture.Bridge NativeLongAsk
open NativeQuery.DynamicFiniteReader NativeQuery.NativeSyntaxPrimcodable
open NativeLongAsk.HistoricalQuietGraph NativeConcreteOrdinal
open scoped NativeQuery.NativeSyntaxPrimcodable
attribute [local irreducible] sourceOrdinalRank readerState readerRaw
theorem nativeRankLossExact (p : PR 2)
    (hp : ∀ c n,test p c n=firstSeen (Denumerable.ofNat Code c) n) (c : Code) :
    sourceOrdinalRank source (readerState p (Encodable.encode c)) =
      profile (haltRankTree c) (fun _=>0) := by
  rw [readerOrdinalRank]
  simp only [hp,Denumerable.ofNat_encode,haltRankTree,profile,repeatsRank]

theorem nativeRankLoss (D : DecoratedRank) (m : Term→Nat) (hm : Computable m)
    (hvalid : ∀ p : PR 2,∀ c,D.valid (m (readerRaw p c)))
    (hmajor : ∀ p : PR 2,∀ c,sourceOrdinalRank source (readerState p c)≤D.value (m (readerRaw p c))) :
    ∃ p : PR 2,∃ c : Nat,
      sourceOrdinalRank source (readerState p c)=1 ∧ Ordinal.omega0≤D.value (m (readerRaw p c)) := by
  obtain ⟨p,hp⟩:=firstSeenLiteral
  let family (c : Code) := m (readerRaw p (Encodable.encode c))
  have hc : Computable family := hm.comp ((readerRawComputable p).comp Computable.encode)
  have hv (c : Code) : D.valid (family c) := hvalid p _
  have hh (c : Code) : profile (haltRankTree c) (fun _=>0)≤D.value (family c) := by
    rw [←nativeRankLossExact p hp c]
    exact hmajor p _
  obtain ⟨c,hr,hm⟩:=decoratedRankLoss D family hc hv hh
  exact ⟨p,Encodable.encode c,(nativeRankLossExact p hp c).trans hr,hm⟩

theorem nativeRankFinite (p : PR 2)
    (hp : ∀ c n,test p c n=firstSeen (Denumerable.ofNat Code c) n) (c : Code) :
    sourceOrdinalRank source (readerState p (Encodable.encode c))<Ordinal.omega0 := by
  rw [nativeRankLossExact p hp c]
  by_cases h:(c.eval 0).Dom
  · obtain ⟨n,hn⟩:=(haltSeenExact c).mpr h
    have ex : ∃ n,haltSeen c n=true := ⟨n,hn⟩
    have hs:=Nat.find_spec ex
    have hm (i : Nat) (hi:i<Nat.find ex) : haltSeen c i=false := by
      cases e:haltSeen c i with
      | false=>rfl
      | true=>exact False.elim (Nat.not_le_of_lt hi (Nat.find_min' ex e))
    rw [haltRankSome c hs hm]
    exact Ordinal.lt_omega0.mpr ⟨Nat.find ex+1,by simp⟩
  · rw [haltRankNone c h]
    exact Ordinal.one_lt_omega0
#print axioms nativeRankLossExact
#print axioms nativeRankLoss
#print axioms nativeRankFinite
end OrdinalAnalysis.Continuation

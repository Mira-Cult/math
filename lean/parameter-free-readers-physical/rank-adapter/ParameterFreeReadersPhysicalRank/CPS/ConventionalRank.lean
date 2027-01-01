import ParameterFreeReadersPhysicalRank.CPS.TypedPhysicalRank
import GradedClocks.ClosedOpening.BoardClockRank
import ParameterFreeReadersRank.ChronologicalTreeRank
import ParameterFreeReadersRank.PositiveRankCofinality
namespace ParameterFreeReaders.PhysicalPlacement
open Aperture Aperture.Tree Aperture.Graded Aperture.Graded.Port Aperture.Graded.ParametricRealize
open ParameterFreeReaders.Buchholz ParameterFreeReaders.VeblenWitness
open Ordinal
set_option autoImplicit false

/-- Exact conventional ordinal of a selected physical strategy from
the actual original positive reader at arbitrary positive levels. -/
theorem positivePhysicalConventionalRank (m k : Nat) (hm : 0<m) (hk : 0<k) :
    let := presentationWellOrder m k hm hk
    ∃ d p, ∃ root : Static m d (Plan.initial p),
      ∃ hs : Stops (strategyRules root) Graded.start,
        ordinalRank (branch ParametricRealize.visible Graded.start (accessible hs))=
          Ordinal.type (presentationRelation m k) ∧
        ∀ full : Bool, Ordinal.type (presentationRelation m k)≤ordinalRank
          (branch (fun op=>full || boardPrompt op) Graded.start (accessible (boardStops m d))) := by
  let := presentationWellOrder m k hm hk
  obtain ⟨d,p,root,hs,hr,hl⟩:=positiveReaderPhysicalRank m k hm hk
  have eq:=positiveActualComparisonRank m k hm hk
  exact ⟨d,p,root,hs,hr.trans eq,fun full=>eq.symm ▸ hl full⟩

theorem cutPhysicalConventionalRank {m k : Nat} (c : CutTIProgram m k) (hm : 0<m) (hk : 0<k) :
    let := presentationWellOrder m k hm hk
    ∃ d p, ∃ root : Static m d (Plan.initial p),
      ∃ hs : Stops (strategyRules root) Graded.start,
        ordinalRank (branch ParametricRealize.visible Graded.start (accessible hs))=
          Ordinal.type (presentationRelation m k) ∧
        ∀ full : Bool, Ordinal.type (presentationRelation m k)≤ordinalRank
          (branch (fun op=>full || boardPrompt op) Graded.start (accessible (boardStops m d))) := by
  let := presentationWellOrder m k hm hk
  obtain ⟨d,p,root,hs,hr,hl⟩:=cutReaderPhysicalRank c
  have eq:=cutActualComparisonRank c hm hk
  exact ⟨d,p,root,hs,hr.trans eq,fun full=>eq.symm ▸ hl full⟩

/-- Both original literal grade-zero clock caps already contain the
selected physical query rank, at the same finite physical width. -/
theorem positiveLiteralClockLower (m k : Nat) (hm : 0<m) (hk : 0<k) :
    let := presentationWellOrder m k hm hk
    ∃ d, ∀ full : Bool, Ordinal.type (presentationRelation m k) ≤ ordinalRank (cap 0 d full) := by
  let := presentationWellOrder m k hm hk
  obtain ⟨C⟩:=positiveReaderPhysical m k hm
  obtain ⟨d,_,root,hs,ht,hBoard⟩:=C.observation (positiveCPSObservation m k hm hk)
  refine ⟨d,fun full=>?_⟩
  rw [←positiveActualComparisonRank m k hm hk]
  exact ordinalRankMono (hBoard.clockCapLower full)

/-- At each fixed positive opening level the actual all-choice board
ranks are cofinal above the independently defined conventional cut
ceiling. This is the lower bound, not a fixed-level all-plays upper. -/
theorem physicalLevelCofinal (m : Nat) (hm : 0<m) (α : Ordinal) (ha : α<finiteLevelOrdinal m) :
    ∃ d p, ∃ root : Static m d (Plan.initial p),
      ∃ hs : Stops (strategyRules root) Graded.start,
        α<ordinalRank (branch ParametricRealize.visible Graded.start (accessible hs)) ∧
        ∀ full : Bool, α<ordinalRank
          (branch (fun op=>full || boardPrompt op) Graded.start (accessible (boardStops m d))) := by
  obtain ⟨k,hk,hcut⟩:=cutTypesLevelCofinal m hm α ha
  let := presentationWellOrder m k hm hk
  obtain ⟨d,p,root,hs,hr,hl⟩:=positivePhysicalConventionalRank m k hm hk
  exact ⟨d,p,root,hs,by rw [hr]; exact hcut,fun full=>hcut.trans_le (hl full)⟩

theorem physicalUnionCofinal (α : Ordinal) (ha : α<countableBuchholzOrdinal) :
    ∃ m, 0<m ∧ ∃ d p, ∃ root : Static m d (Plan.initial p),
      ∃ hs : Stops (strategyRules root) Graded.start,
        α<ordinalRank (branch ParametricRealize.visible Graded.start (accessible hs)) ∧
        ∀ full : Bool, α<ordinalRank
          (branch (fun op=>full || boardPrompt op) Graded.start (accessible (boardStops m d))) := by
  obtain ⟨m,k,hm,hk,hcut⟩:=cutTypesCofinal α ha
  let := presentationWellOrder m k hm hk
  obtain ⟨d,p,root,hs,hr,hl⟩:=positivePhysicalConventionalRank m k hm hk
  exact ⟨m,hm,d,p,root,hs,by rw [hr]; exact hcut,fun full=>hcut.trans_le (hl full)⟩

/-- Selected physical strategies implementing the original positive
reader family. Membership is by equality of actual query trees,
not by comparing a proposed ordinal label. -/
def physicalPositiveLevelRanks (m : Nat) (hm : 0<m) : Set Ordinal :=
  {α | ∃ k, ∃ _hk : 0<k,
    ∃ d p, ∃ root : Static m d (Plan.initial p),
      ∃ hs : Stops (strategyRules root) Graded.start,
        branch ParametricRealize.visible Graded.start (accessible hs)=
          actualQueryTree (positiveReaderOp m k)
            (closedReader_accessible (positiveReaderLevel m k hm).typed (positiveReaderOp m k)) ∧
        α=ordinalRank (branch ParametricRealize.visible Graded.start (accessible hs))}

theorem physicalPositiveLevelRanksExact (m : Nat) (hm : 0<m) :
    physicalPositiveLevelRanks m hm=positiveLevelRanks m hm := by
  ext α
  constructor
  · rintro ⟨k,hk,d,p,root,hs,he,hr⟩
    refine ⟨k,hk,?_⟩
    rw [hr,he]
    let := presentationWellOrder m k hm hk
    exact (positiveActualComparisonRank m k hm hk).trans (positiveRankValueExact m k hm hk).symm
  · rintro ⟨k,hk,rfl⟩
    obtain ⟨C⟩:=positiveReaderPhysical m k hm
    obtain ⟨d,_,root,hs,ht,hBoard⟩:=C.observation (positiveCPSObservation m k hm hk)
    refine ⟨k,hk,d,C.plan.height,root,hs,ht,?_⟩
    rw [ht]
    let := presentationWellOrder m k hm hk
    exact (positiveRankValueExact m k hm hk).trans (positiveActualComparisonRank m k hm hk).symm

theorem physicalPositiveLevelRanksSup (m : Nat) (hm : 0<m) :
    IsLUB (physicalPositiveLevelRanks m hm) (finiteLevelOrdinal m) := by
  rw [physicalPositiveLevelRanksExact]; exact positiveLevelRanksSup m hm

def physicalPositiveRanks : Set Ordinal := {α | ∃ m, ∃ hm : 0<m, α∈physicalPositiveLevelRanks m hm}

theorem physicalPositiveRanksExact : physicalPositiveRanks=positiveRanks := by
  ext α
  constructor
  · rintro ⟨m,hm,h⟩
    rw [physicalPositiveLevelRanksExact] at h
    obtain ⟨k,hk,he⟩:=h
    exact ⟨m,k,hm,hk,he⟩
  · rintro ⟨m,k,hm,hk,he⟩
    exact ⟨m,hm,by rw [physicalPositiveLevelRanksExact]; exact ⟨k,hk,he⟩⟩

theorem physicalPositiveRanksSup : IsLUB physicalPositiveRanks countableBuchholzOrdinal := by
  rw [physicalPositiveRanksExact]; exact positiveRanksSup

#print axioms positiveLiteralClockLower
#print axioms positivePhysicalConventionalRank
#print axioms cutPhysicalConventionalRank
#print axioms physicalLevelCofinal
#print axioms physicalUnionCofinal
#print axioms physicalPositiveLevelRanksSup
#print axioms physicalPositiveRanksSup
end ParameterFreeReaders.PhysicalPlacement

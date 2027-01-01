import OrdinalAnalysisAdaptersBuchholzPi11Proof436.ReadyDerive
import ParameterFreeReaders.BuchholzIDSourceRowInterpretation
set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096
namespace ParameterFreeReaders.Buchholz.ID.Candidates
open Aperture.Bridge Aperture.PRA
open _root_.ParameterFreeReaders.Buchholz.ID

theorem equalizedClausePRA (history : PR 2) (op : PR 3) (Γ : Sequent)
    (h : ClauseProof history op Γ) : ClauseProof history op (arithmeticPart Γ ++ (rowPairs Γ).map (RowPair.eqFormula eqSymbol)) := by
  apply clauseProofOfModel
  · intro a ha
    rcases List.mem_append.mp ha with ha|ha
    · exact (arithmeticPartSound ha).2
    · obtain ⟨r,hr,rfl⟩:=List.mem_map.mp ha;trivial
  · intro M _ _ ν
    have hh := Aperture.PRA.Object.sound h (fun _ e=>False.elim e) ν (fun q hq=>False.elim (List.not_mem_nil hq))
    obtain ⟨A,hA,hv⟩ := (praClauseHolds history op (atomicGuards Γ) ν).mp hh
    rcases List.mem_append.mp hA with hA|hA
    · exact ⟨A,List.mem_append.mpr (Or.inl hA),hv⟩
    · obtain ⟨P,hP,hq⟩:=List.mem_flatMap.mp hA
      obtain ⟨Q,hQ,hG⟩:=List.mem_filterMap.mp hq
      obtain ⟨i,a,b,rfl,rfl,rfl⟩:=conflictGuardRead hG
      have he:= (eqAtomModel history op a b ν).mp hv
      refine ⟨(RowPair.mk i a b).eqFormula eqSymbol,List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨_,rowPairsComplete i a b hP hQ,rfl⟩)),?_⟩
      exact (eqAtomModel history op b a ν).mpr he.symm

namespace PRAReady
variable {history : PR 2} {op : PR 3} {B : Bank} {truth : Nat→List Nat→Bool}

theorem equalizedClause (hEq : ∀ x y,truth eqSymbol [x,y]=true ↔ x=y) {Γ : Sequent}
    (h : OpenAxValid truth Γ) (hr : ClauseProof history op Γ) :
    PRAReady history op (ParameterFreeReaders.Buchholz.ID.equalizedClause (B:=B) eqSymbol hEq h) := by
  intro Δ hΔ
  have he : Δ= arithmeticPart Γ ++ (rowPairs Γ).map (RowPair.eqFormula eqSymbol) := by simpa [ParameterFreeReaders.Buchholz.ID.equalizedClause,StandardProof.atomicRoster] using hΔ
  rw [he];exact equalizedClausePRA history op Γ hr

theorem mapPairProof (hEq : ∀ x y,truth eqSymbol [x,y]=true ↔ x=y) (φ : Nat→Formula) (r : RowPair) :
    PRAReady history op (ParameterFreeReaders.Buchholz.ID.mapPairProof (B:=B) eqSymbol hEq φ r) := by
  unfold ParameterFreeReaders.Buchholz.ID.mapPairProof
  exact equalityTransport hEq _ _ _

theorem mapDischargePairs {Γ : Sequent} (hEq : ∀ x y,truth eqSymbol [x,y]=true ↔ x=y)
    (φ : Nat→Formula) (rs : List RowPair)
    (hr : ∀ r∈rs,Formula.row r.row r.posTerm true∈Γ ∧ Formula.row r.row r.negTerm false∈Γ)
    (d : StandardProof B truth (rs.map (RowPair.eqFormula eqSymbol) ++ Γ.map (Formula.mapRows φ)))
    (hd : PRAReady history op d) :
    PRAReady history op (ParameterFreeReaders.Buchholz.ID.mapDischargePairs eqSymbol hEq φ rs hr d) := by
  induction rs with
  | nil=>exact hd
  | cons r rs ih=>
    unfold ParameterFreeReaders.Buchholz.ID.mapDischargePairs
    apply ih
    apply cut
    · exact hd
    · apply weaken
      exact mapPairProof hEq φ r

theorem mapOpenAxiom {Γ : Sequent} (hEq : ∀ x y,truth eqSymbol [x,y]=true ↔ x=y)
    (φ : Nat→Formula) (h : OpenAxValid truth Γ) (hr : ClauseProof history op Γ) :
    PRAReady history op (ParameterFreeReaders.Buchholz.ID.mapOpenAxiom (B:=B) eqSymbol hEq φ h) := by
  unfold ParameterFreeReaders.Buchholz.ID.mapOpenAxiom
  apply mapDischargePairs
  apply weaken
  exact equalizedClause hEq h hr
end PRAReady

#print axioms equalizedClausePRA
#print axioms PRAReady.mapOpenAxiom
end ParameterFreeReaders.Buchholz.ID.Candidates

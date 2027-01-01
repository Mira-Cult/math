import OrdinalAnalysisAdaptersBuchholzPi11Proof436.ReadyOracleTag
set_option autoImplicit false
set_option maxHeartbeats 400000
set_option maxRecDepth 2048
namespace ParameterFreeReaders.Buchholz.ID.ND
open Candidates Aperture.Bridge
variable {B : Bank}
theorem taggedEntryRosterReady (history : PR 2) (p : PR 3)
    (hEq : ∀ x y,runtimeTruth history p eqSymbol [x,y]=true ↔ x=y)
    (oracle : Nat) (W F : Formula) (e : NTerm) (n : Nat) (P : Formula)
    (hp : (n,P)∈taggedEntryRoster eqSymbol oracle W F e) :
    Nonempty {d : StandardProof B (runtimeTruth history p) [.ex P] // PRAReady history p d} := by
  simp only [taggedEntryRoster,List.mem_cons,List.mem_map] at hp
  rcases hp with hp|⟨⟨i,C⟩,hc,he⟩
  · cases hp
    exact ⟨⟨bitTotal eqSymbol hEq W e,bitTotal_ready history p hEq W e⟩⟩
  · cases he
    exact ⟨⟨taskTotal eqSymbol oracle W C e hEq,taskTotal_ready history p oracle W C e hEq⟩⟩
theorem taggedEntryTotalReady (history : PR 2) (p : PR 3)
    (hEq : ∀ x y,runtimeTruth history p eqSymbol [x,y]=true ↔ x=y)
    (oracle : Nat) (W F : Formula) (e t : NTerm) :
    Nonempty {d : StandardProof B (runtimeTruth history p) [tagTotalFormula eqSymbol (taggedEntryRoster eqSymbol oracle W F e) t] // PRAReady history p d} := by
  let total := fun n P h=>(Classical.choice (taggedEntryRosterReady (B:=B) history p hEq oracle W F e n P h)).val
  have ht : ∀ n P h,PRAReady history p (total n P h) := fun n P h=>(Classical.choice (taggedEntryRosterReady (B:=B) history p hEq oracle W F e n P h)).property
  exact ⟨⟨tagTotal eqSymbol hEq _ t total, tagTotal_ready history p hEq _ t total ht⟩⟩
attribute [local simp] bitEntryAt taskTotalAt
derive_ready_relative taggedBitRead
derive_ready_relative taggedTaskRead
#print axioms taggedEntryTotalReady
end ParameterFreeReaders.Buchholz.ID.ND

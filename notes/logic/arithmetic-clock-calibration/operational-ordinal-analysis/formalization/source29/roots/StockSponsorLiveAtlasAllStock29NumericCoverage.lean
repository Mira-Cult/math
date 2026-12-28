import StockSponsorLiveAtlasLocalUnaryComplement
import StockSponsorLiveAtlasLocalImpLComplete
import StockSponsorLiveAtlasLocalOrLComplete
import StockSponsorLiveAtlasLocalAllLComplete
import StockSponsorLiveAtlasLocalAllRComplete
import StockSponsorLiveAtlasLocalExRComplete
import StockSponsorLiveAtlasLocalExLComplete

/-! Thin exhaustive composition only: the already exact first16, seven low
unary callbacks, and six actual higher source packet callbacks. Whole
Stock coverage is discharged by source constructor cases, not an
assumed visited-domain property or examination of a future execution. -/
set_option warningAsError true
set_option autoImplicit false

namespace StockSponsor.Live.AtlasLocal.AllStock29Numeric
open Aperture.Bridge (PR)
open Aperture.Code (unary)
open StockTheoryLeafEnvelope (Root)
open StockLazyShellLocal (Handle)
open StockIndexedCutTree (Frame)
open StockIndexedUnifiedPRSourceArena (Locator sourceKey)
open Aperture.Tier.RigidLazyCompiler.SourceCodes (root proof decodeNode)
open Z3Source (Pf)

def highTable : PacketTable :=
  [(11,rawAuthoredBinaryPacket),(16,rawAuthoredBinaryPacket),
   (19,rawAuthoredQuantPacket),(20,rawAuthoredEigenPacket),
   (21,rawAuthoredQuantPacket),(22,rawAuthoredEigenPacket)]

def higherTag : Pf → Prop
  | .impL .. | .orL .. | .allL .. | .allR .. | .exR .. | .exL .. => True
  | _ => False

theorem threeWayDomain (p : Pf) : supportedTag p ∨ unarySupported p ∨ higherTag p := by
  cases p <;> simp [supportedTag,unarySupported,higherTag]

theorem higherExact {R : Root} {k : Nat} {F : Frame} (hk : 1 < k)
    (u : Handle R k F) (kind : higherTag u.source.cursor.proof) :
    ∃ f, highTable.lookup (sourceOpcode u.source.cursor.proof) = some f ∧
      unary f (sourceKey (root R) u) = realPacket hk ⟨F,u⟩ := by
  cases own : u.source.cursor.proof <;> simp only [own,higherTag] at kind <;> try contradiction
  case impL l r =>
    have i : sourceOpcode (.impL l r) = 11 := by rw [sourceOpcode,proof,decodeNode]
    refine ⟨rawAuthoredBinaryPacket,?_,actualImpLAtlasPacket hk u own⟩
    rw [i] <;> rfl
  case orL l r =>
    have i : sourceOpcode (.orL l r) = 16 := by rw [sourceOpcode,proof,decodeNode]
    refine ⟨rawAuthoredBinaryPacket,?_,actualOrLAtlasPacket hk u own⟩
    rw [i] <;> rfl
  case allL s a w p =>
    have i : sourceOpcode (.allL s a w p) = 19 := by rw [sourceOpcode,proof,decodeNode]
    refine ⟨rawAuthoredQuantPacket,?_,actualAllLAtlasPacket hk u own⟩
    rw [i] <;> rfl
  case allR s a q p =>
    have i : sourceOpcode (.allR s a q p) = 20 := by rw [sourceOpcode,proof,decodeNode]
    refine ⟨rawAuthoredEigenPacket,?_,actualAllRAtlasPacket hk u own⟩
    rw [i] <;> rfl
  case exR s a w p =>
    have i : sourceOpcode (.exR s a w p) = 21 := by rw [sourceOpcode,proof,decodeNode]
    refine ⟨rawAuthoredQuantPacket,?_,actualExRAtlasPacket hk u own⟩
    rw [i] <;> rfl
  case exL s a q p =>
    have i : sourceOpcode (.exL s a q p) = 22 := by rw [sourceOpcode,proof,decodeNode]
    refine ⟨rawAuthoredEigenPacket,?_,actualExLAtlasPacket hk u own⟩
    rw [i] <;> rfl

def uncovered16 : PacketTable := unaryLogicalTable ++ highTable

theorem exactUncovered16 {R : Root} {k : Nat} (hk : 1 < k) :
    RemainingExact (R:=R) hk uncovered16 := by
  intro F u old
  cases low : unaryLogicalTable.lookup (sourceOpcode u.source.cursor.proof) with
  | some f =>
    refine ⟨f,?_,unaryExtensionExact hk u f low⟩
    rw [uncovered16,lookupUnion,low] <;> rfl
  | none =>
    rcases threeWayDomain u.source.cursor.proof with first | later
    · have h := (supportedByOpcode _).1 first
      simp [old] at h
    · rcases later with ordinary | high
      · have h := (unaryByOpcode _).1 ordinary
        simp [low] at h
      · obtain ⟨f,row,exactRow⟩ := higherExact hk u high
        refine ⟨f,?_,exactRow⟩
        rw [uncovered16,lookupUnion,low]
        exact row

def allStockPacketPR : PR 1 := completedPacket uncovered16

theorem allStockPacketExact {R : Root} {k : Nat} (hk : 1 < k) (u : Locator R k) :
    unary allStockPacketPR (sourceKey (root R) u.2) = realPacket hk u :=
  exactCompleted hk uncovered16 (exactUncovered16 (R:=R) hk) u

#print axioms threeWayDomain
#print axioms allStockPacketExact
end StockSponsor.Live.AtlasLocal.AllStock29Numeric

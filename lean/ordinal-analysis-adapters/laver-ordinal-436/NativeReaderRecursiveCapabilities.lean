import NativeRankSelectorCapabilities
import RecursiveCertificateSearch
import ExactReaderMachine
import NativeReceiptAlignment

/-! The exact-rank host profiles carry the literal recursive-machine
realizations of the very same selected native reader. -/
namespace OrdinalAnalysisAdapters.LaverConcrete
open OrdinalAnalysis OrdinalAnalysis.Adapters
open NativeLongAsk NativeLongAsk.HistoricalQuietGraph NativeLazyReceipt NativeConcreteOrdinal
open NativeLongAsk.FinitePlan.Numeric.HistoricalCodec
open NativeQuery.ExactReaderMachine NativeQuery.RecursiveCertificateSearch
open Aperture.Batch
open Ordinal
noncomputable section

/-- Read back the literal historical program encoding using the
existing verified syntax decoder. -/
def decodeHistorical (n : Nat) : Option Term :=
  ReceiptProofPlan.Numeric.decTerm (ReceiptProofPlan.Numeric.treeDecode n)
theorem decodeHistoricalExact (t : Term) : decodeHistorical (tCode t)=some t := by
  unfold decodeHistorical
  rw [←NativeQuery.NativeSourceReceiptExact.termCodeEq]
  simp [ReceiptProofPlan.Numeric.tCode, ReceiptProofPlan.Numeric.tree_roundtrip]

/-- The decoder uses the actual term parser, checks canonical numerical
readback, and restricts to admitted terms. Admission is a host predicate,
not a claim that arbitrary typed-root admission is decidable. -/
def admittedCodec (P : Term→Prop) : CodeEncoding {t : Term // P t} := by
  classical
  exact {
    encode := fun p=>tCode p.val
    decode := fun n=>match decodeHistorical n with
      | none=>none
      | some t=>if h : P t ∧ tCode t=n then some ⟨t,h.1⟩ else none
    decodeEncode := fun p=>by
      rw [decodeHistoricalExact]
      exact dite_eq_left ⟨p.property,rfl⟩
    canonical := fun n p h=>by
      cases he : decodeHistorical n with
      | none=>simp [he] at h
      | some t=>
        simp only [he] at h
        split at h
        · rename_i e; cases Option.some.inj h; exact e.2
        · contradiction
  }

def nameCodec : CodeEncoding Nat where
  encode := id
  decode := some
  decodeEncode _ := rfl
  canonical _ _ h := (Option.some.inj h).symm

namespace FixedRankSelector
open NativeQuery.GradeRankSelector

def programCodec (g : Nat) : CodeEncoding (Program g) :=
  admittedCodec _

/-- The profile keeps the grade externally fixed; the actual recursive
machine is specialized by pairing the constant grade with its input. -/
theorem fixedUnaryMachine (g : Nat) : ∃ c : Nat.Partrec.Code, ∀ a,
    Nat.Partrec.Code.eval c a = Part.some (tCode (selectTerm g a)) := by
  have h : Computable (fun a : Nat=>tCode (selectTerm g a)) :=
    fixedSelectTermComputable.comp ((Computable.const g).pair Computable.id)
  obtain ⟨c,hc⟩ := Nat.Partrec.Code.exists_code.mp (Partrec.nat_iff.mp h.partrec)
  exact ⟨c,fun a=>congrFun hc a⟩

def recursiveSelector (g : Nat) : Capability.Calibration.ExactRankSelector
    (RealizationBackend.recursive machine nameCodec (programCodec g))
    (Ordinal.typein (nameOrder g).lt) (rank g) (·=·) where
  select := select g
  realization := by
    let c := Classical.choose (fixedUnaryMachine g)
    have hc := Classical.choose_spec (fixedUnaryMachine g)
    refine ⟨⟨Encodable.encode c,?_,?_⟩,⟨machineDeterministic⟩⟩
    · simp [machine]
    · intro a
      change ∃ d : Nat.Partrec.Code, Encodable.decode (Encodable.encode c)=some d ∧
        tCode (selectTerm g a) ∈ Nat.Partrec.Code.eval d a
      exact ⟨c,Encodable.encodek _,by rw [hc]; exact Part.mem_some _⟩
  exact a := (selectedRank g a).symm

abbrev RecursiveDictionary (g : Nat) := Capability.Calibration.ExactRankSelector
    (RealizationBackend.recursive machine nameCodec (programCodec g))
    (Ordinal.typein (nameOrder g).lt) (rank g) (·=·)
instance providesRecursiveSelector (g : Nat) : Provides (profile g) RecursiveDictionary :=
  provide _ _ (recursiveSelector g)
example (g : Nat) : Provides (profile g) RecursiveDictionary := inferInstance
#print axioms recursiveSelector
#print axioms providesRecursiveSelector
end FixedRankSelector

namespace GlobalRankSelector
open NativeQuery.LocalMasterSelector

def programCodec : CodeEncoding Program :=
  admittedCodec _

def recursiveSelector : Capability.Calibration.ExactRankSelector
    (RealizationBackend.recursive machine nameCodec programCodec)
    (Ordinal.typein nameOrder.lt) rank (·=·) where
  select := select
  realization := by
    let c := Classical.choose masterSelectTermMachineExists
    have hc := Classical.choose_spec masterSelectTermMachineExists
    refine ⟨⟨Encodable.encode c,?_,?_⟩,⟨machineDeterministic⟩⟩
    · simp [machine]
    · intro a
      change ∃ d : Nat.Partrec.Code, Encodable.decode (Encodable.encode c)=some d ∧
        tCode (selectTerm a) ∈ Nat.Partrec.Code.eval d a
      exact ⟨c,Encodable.encodek _,by rw [hc]; exact Part.mem_some _⟩
  exact a := (selectedRank a).symm

abbrev RecursiveDictionary (_ : Unit) := Capability.Calibration.ExactRankSelector
    (RealizationBackend.recursive machine nameCodec programCodec)
    (Ordinal.typein nameOrder.lt) rank (·=·)
instance providesRecursiveSelector : Provides profile RecursiveDictionary :=
  provide _ _ recursiveSelector
example : Provides profile RecursiveDictionary := inferInstance
#print axioms decodeHistoricalExact
#print axioms admittedCodec
#print axioms recursiveSelector
#print axioms providesRecursiveSelector
end GlobalRankSelector
end
end OrdinalAnalysisAdapters.LaverConcrete

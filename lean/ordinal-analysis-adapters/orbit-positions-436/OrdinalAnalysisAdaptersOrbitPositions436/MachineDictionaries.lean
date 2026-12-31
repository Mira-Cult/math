import OrdinalAnalysisAdaptersOrbitPositions436.UniformMachineCapability
set_option autoImplicit false
set_option warningAsError true
namespace NativeLongAsk.OrderSemantic.OrbitPosition
open OrdinalAnalysis
open ParameterFreeReaders.Buchholz (uncode)

/-- A chosen witness of the already checked real machine computation,
not an executable selector from an arbitrary supplied proof of uniformity. -/
noncomputable def branchMachineDictionary {I : Index} (C : CoherentTags I)
    (U : UniformTags C) (R : RecursiveIndex I) :
    Capability.Realization.GraphFunctionRealization actualRecursiveMachine
      branchInputEncoding branchOutputEncoding
      (fun p : Nat × Nat × Nat => branchEncoded C (uncode p.1) p.2) :=
  Classical.choice (branchMachineRealization C U R)

/-- The same normalized fundamental sequence evaluated by a real machine.
The existence proof provides an accepted index with total exact output. -/
noncomputable def tagSequenceDictionary {I : Index} (C : CoherentTags I)
    (U : UniformTags C) :
    Capability.Realization.GraphFunctionRealization actualRecursiveMachine
      tagPairEncoding branchOutputEncoding
      (fun p : Nat × Nat => uniformTagSequence C p.1 p.2) :=
  Classical.choice (tagSequenceMachine C U)

/-- The independent raw numerical source and Key image codecs keep the
admitted subtype proof in the decoder. Both decoders are executable. -/
def indexCarrierCodec (I : Index) : CodeEncoding (indexOrder I).Carrier where
  encode a := a.val
  decode n := if h : I.valid n=true then some ⟨n,h⟩ else none
  decodeEncode a := by
    rw [dite_eq_left (show I.valid a.val=true from a.property)]
    rfl
  canonical n a h := by
    split at h
    · exact congrArg Subtype.val (Option.some.inj h).symm
    · contradiction

def positionCarrierCodec {I : Index} (M : RecursivePositionMap I) : CodeEncoding (positionOrder M).Carrier where
  encode a := a.val
  decode n := if h : M.domain n=true then some ⟨n,h⟩ else none
  decodeEncode a := by
    rw [dite_eq_left (show M.domain a.val=true from a.property)]
    rfl
  canonical n a h := by
    split at h
    · exact congrArg Subtype.val (Option.some.inj h).symm
    · contradiction

/-- Effective embedding of the actual source carrier into the exact Key
image, by the same forward map as the verified structural isomorphism. -/
theorem positionMachineWitness {I : Index} (M : RecursivePositionMap I) :
    Nonempty (Capability.Realization.EffectiveEmbedding M.orderIsomorphism.forward
      actualRecursiveMachine (indexCarrierCodec I) (positionCarrierCodec M)) := by
  have h : Nat.Partrec (fun n => Part.some (M.forward n)) := Partrec.nat_iff.mp M.forwardComp.partrec
  obtain ⟨c,hc⟩ := Nat.Partrec.Code.exists_code.mp h
  refine ⟨⟨Encodable.encode c,by simp [actualRecursiveMachine],?_⟩⟩
  intro a
  refine ⟨c,by simp,?_⟩
  change M.forward a.val ∈ Nat.Partrec.Code.eval c a.val
  rw [hc]
  exact Part.mem_some_iff.mpr rfl

noncomputable def positionEmbeddingMachine {I : Index} (M : RecursivePositionMap I) :
    Capability.Realization.EffectiveEmbedding M.orderIsomorphism.forward
      actualRecursiveMachine (indexCarrierCodec I) (positionCarrierCodec M) :=
  Classical.choice (positionMachineWitness M)

#print axioms branchMachineDictionary
#print axioms tagSequenceDictionary
#print axioms positionEmbeddingMachine
end NativeLongAsk.OrderSemantic.OrbitPosition

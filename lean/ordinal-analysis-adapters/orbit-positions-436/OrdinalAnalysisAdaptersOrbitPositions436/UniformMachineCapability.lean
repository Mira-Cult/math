import OrdinalAnalysisAdaptersOrbitPositions436.UniformFundamental
import OrdinalAnalysis.EffectiveComparison
set_option autoImplicit false
set_option warningAsError true
namespace NativeLongAsk.OrderSemantic.OrbitPosition
open OrdinalAnalysis Nat.Partrec.Code
open ParameterFreeReaders.Buchholz (uncode code_uncode)

def actualRecursiveMachine:ComputationPresentation where
  name:="Mathlib Nat.Partrec.Code"
  accepts n:=(Encodable.decode (α:=MachineCode) n).isSome
  evaluates p x y:=∃ c:MachineCode,Encodable.decode (α:=MachineCode) p=some c∧y∈eval c x

theorem actualRecursiveMachineDeterministic:
    Capability.Realization.ComputationDeterministic actualRecursiveMachine:=by
  rintro p x y z ⟨c,hc,hy⟩ ⟨d,hd,hz⟩
  rw [hc] at hd
  cases Option.some.inj hd
  exact Part.mem_unique hy hz

def branchInputEncoding:CodeEncoding (Nat×Nat×Nat) where
  encode p:=Nat.pair p.1 (Nat.pair p.2.1 p.2.2)
  decode n:=some ((Nat.unpair n).1,(Nat.unpair (Nat.unpair n).2).1,(Nat.unpair (Nat.unpair n).2).2)
  decodeEncode p:=by rcases p with ⟨t,j,n⟩;simp [Nat.unpair_pair]
  canonical n p h:=by
    cases h
    simp [Nat.pair_unpair]

def branchOutputEncoding:CodeEncoding Nat where
  encode n:=n
  decode n:=some n
  decodeEncode _:=rfl
  canonical _ _ h:=(Option.some.inj h).symm

/-- A witness in the actual independent partial recursive machine
presentation for the uniformly total raw evaluator. No PR claim; the
program code is genuinely accepted and computes the exact branch on
every encoded input. -/
theorem branchMachineRealization {I:Index}(C:CoherentTags I)(U:UniformTags C)(R:RecursiveIndex I):
    Nonempty (Capability.Realization.GraphFunctionRealization actualRecursiveMachine
      branchInputEncoding branchOutputEncoding
      (fun p:Nat×Nat×Nat=>branchEncoded C (uncode p.1) p.2)):=by
  obtain ⟨c,H⟩:=branchFixedCode C U R
  refine ⟨⟨Encodable.encode c,by simp [actualRecursiveMachine],?_⟩⟩
  intro p
  refine ⟨c,by simp,?_⟩
  have h:=branchFixedExact C c H (uncode p.1) p.2
  rw [code_uncode] at h
  change branchEncoded C (uncode p.1) p.2∈branchCall c p.1 p.2
  rw [h]
  exact Part.mem_some_iff.mpr rfl

def tagPairEncoding:CodeEncoding (Nat×Nat) where
  encode p:=Nat.pair p.1 p.2
  decode n:=some (Nat.unpair n)
  decodeEncode p:=by rcases p with ⟨a,n⟩;simp [Nat.unpair_pair]
  canonical n p h:=by cases h;simp [Nat.pair_unpair]

/-- Uniform numerical machine for the normalized tag sequence. On every
admitted limit this is the same sequence as the neutral dictionary. -/
theorem tagSequenceMachine {I:Index}(C:CoherentTags I)(U:UniformTags C):
    Nonempty (Capability.Realization.GraphFunctionRealization actualRecursiveMachine
      tagPairEncoding branchOutputEncoding
      (fun p:Nat×Nat=>uniformTagSequence C p.1 p.2)):=by
  have h:Nat.Partrec (Nat.unpaired (fun a n=>Part.some (uniformTagSequence C a n))):=
    Partrec₂.unpaired'.mpr (uniformTagSequenceComp C U).partrec
  obtain ⟨c,hc⟩:=exists_code.mp h
  refine ⟨⟨Encodable.encode c,by simp [actualRecursiveMachine],?_⟩⟩
  intro p
  refine ⟨c,by simp,?_⟩
  change uniformTagSequence C p.1 p.2∈eval c (Nat.pair p.1 p.2)
  rw [hc]
  simp [Nat.unpaired,Nat.unpair_pair]

#print axioms tagSequenceMachine
#print axioms branchMachineRealization
#print axioms actualRecursiveMachineDeterministic
end NativeLongAsk.OrderSemantic.OrbitPosition

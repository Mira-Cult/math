import OrdinalAnalysis.Adapters
import OrdinalAnalysis.Examples

set_option autoImplicit false
namespace OrdinalAnalysis.Adapters.Examples

-- Two profiles with the same theory name but different representations.
-- These are only toy comparators, not examples of complete ordinal analyses.
def naturalOrder : Order Nat := ⟨fun _ => True, fun a b => a < b⟩

def zeroOneSwap (n : Nat) : Nat :=
  match n with
  | 0 => 1
  | 1 => 0
  | k+2 => k+2

def swappedOrder : Order Nat := ⟨fun _ => True, fun a b => zeroOneSwap a < zeroOneSwap b⟩

def naturalProfile : Profile ⟨"toy arithmetic","ordinary presentation",none⟩ (Order Nat) :=
  ⟨naturalOrder⟩

def swappedProfile : Profile ⟨"toy arithmetic","swapped presentation",none⟩ (Order Nat) :=
  ⟨swappedOrder⟩

def naturalDecision : DecisionOps naturalProfile.target where
  legalCheck := fun _ => true
  lessCheck := fun a b => decide (a < b)
  legalExact := fun _ => by simp [naturalProfile,naturalOrder]
  lessExact := fun _ _ _ _ => by simp [naturalProfile,naturalOrder]

def swappedDecision : DecisionOps swappedProfile.target where
  legalCheck := fun _ => true
  lessCheck := fun a b => decide (zeroOneSwap a < zeroOneSwap b)
  legalExact := fun _ => by simp [swappedProfile,swappedOrder]
  lessExact := fun _ _ _ _ => by simp [swappedProfile,swappedOrder]

section
local instance naturalDictionary : Provides naturalProfile DecisionOps :=
  provide naturalProfile DecisionOps naturalDecision
local instance swappedDictionary : Provides swappedProfile DecisionOps :=
  provide swappedProfile DecisionOps swappedDecision

-- Exact typeclass dictionaries picked by the selected profile.
example : compare naturalProfile 0 1 = true := rfl
example : compare swappedProfile 0 1 = false := rfl
example : compare naturalProfile 0 1 = compareExplicit naturalDecision 0 1 := rfl
example : compare swappedProfile 0 1 = compareExplicit swappedDecision 0 1 := rfl
#eval compare naturalProfile 0 1
#eval compare swappedProfile 0 1
end

def omegaTarget : FundamentalTarget (Option Nat) where
  order := OrdinalAnalysis.Examples.omegaOrder
  isLimit := fun a => a = OrdinalAnalysis.Examples.omegaCode

def omegaProfile : Profile ⟨"toy ordinal","omega fundamental sequence",none⟩
    (FundamentalTarget (Option Nat)) := ⟨omegaTarget⟩

def omegaDictionary : FundamentalDictionary omegaProfile.target :=
  OrdinalAnalysis.Examples.omegaSequence

section
local instance omegaProvides : Provides omegaProfile FundamentalDictionary :=
  provide omegaProfile FundamentalDictionary omegaDictionary

example : (fundamental omegaProfile OrdinalAnalysis.Examples.omegaCode 3).val = some 3 := rfl
example : fundamental omegaProfile OrdinalAnalysis.Examples.omegaCode 4 =
    fundamentalExplicit omegaDictionary OrdinalAnalysis.Examples.omegaCode 4 := rfl
example : omegaProfile.target.order.lt
    (fundamental omegaProfile OrdinalAnalysis.Examples.omegaCode 3) OrdinalAnalysis.Examples.omegaCode :=
  fundamental_below omegaProfile _ _ rfl
#eval (fundamental omegaProfile OrdinalAnalysis.Examples.omegaCode 3).val
end

def trivialCompilerTarget : CompilationTarget Nat (fun _ => Nat) where
  admitted := fun _ => True
  valid := fun i o => o = i+1

def compilerProfile : Profile ⟨"toy","successor compiler",none⟩
    (CompilationTarget Nat (fun _ => Nat)) := ⟨trivialCompilerTarget⟩

def compilerDictionary : CompilerDictionary compilerProfile.target where
  compile := fun i => some (i+1)
  exact := fun i => by simp [compilerProfile,trivialCompilerTarget]
  sound := fun _ _ h => by cases h; rfl

section
local instance compilerProvides : Provides compilerProfile CompilerDictionary :=
  provide compilerProfile CompilerDictionary compilerDictionary
example : compile compilerProfile 3 = some 4 := rfl
example : compile compilerProfile 8 = compileExplicit compilerDictionary 8 := rfl
example : compilerProfile.target.valid 3 4 := compile_sound compilerProfile 3 4 rfl
#eval compile compilerProfile 3
end

-- A proof of existence is itself a possible capability dictionary,
-- but it cannot satisfy a different, data-producing dictionary request.
abbrev CompilerExistence {Input : Type} {Output : Input → Type}
    (target : CompilationTarget Input Output) :=
  ∀ i, target.admitted i → ∃ o, target.valid i o

section
local instance compilerLawOnly : Provides compilerProfile CompilerExistence :=
  provide compilerProfile CompilerExistence (fun i _ => ⟨i+1,rfl⟩)

example : CompilerExistence compilerProfile.target :=
  evidence compilerProfile CompilerExistence

example : True := by
  fail_if_success
    have _ : Provides compilerProfile CompilerDictionary := inferInstance
  trivial
end

def proofOnlyFamilyProfile : Profile ⟨"toy","proof existence only",none⟩
    (ProofFamilyTarget Nat Nat Nat) :=
  ⟨fun p a => p = a, id⟩

abbrev ProofExistenceDictionary {Index Formula Proof : Type}
    (target : ProofFamilyTarget Index Formula Proof) :=
  Capability.Derivation.ProofFamily target.accepts target.formula

section
local instance familyLawOnly : Provides proofOnlyFamilyProfile ProofExistenceDictionary :=
  provide proofOnlyFamilyProfile ProofExistenceDictionary ⟨fun i => ⟨i,rfl⟩⟩

example : ProofExistenceDictionary proofOnlyFamilyProfile.target :=
  evidence proofOnlyFamilyProfile ProofExistenceDictionary

example : True := by
  fail_if_success
    have _ : Provides proofOnlyFamilyProfile ProofProducerDictionary := inferInstance
  trivial
end

-- Local instances do not leak beyond their scopes.
example : True := by
  fail_if_success
    have _ : Provides naturalProfile DecisionOps := inferInstance
  trivial

-- The independent toy language has one admitted instruction: successor.
-- Names are natural numbers, and the admitted programs are positive codes.
-- Its actual interpreter computes the code of a program having rank n.
def naturalCodec : CodeEncoding Nat where
  encode := id
  decode := some
  decodeEncode := fun _ => rfl
  canonical := fun _ _ h => (Option.some.inj h).symm

abbrev PositiveProgram := {p : Nat // 0 < p}

def positiveCodec : CodeEncoding PositiveProgram where
  encode := Subtype.val
  decode := fun n => if h : 0 < n then some ⟨n,h⟩ else none
  decodeEncode := fun p => by simp [p.property]
  canonical := by
    intro n p h
    split at h
    · cases h
      rfl
    · contradiction

def successorABI : NumericABI where
  check := fun code => code == 1
  denote := fun code n => if code == 1 then n+1 else 0
  pairInput := fun a b => (a+b)*(a+b)+a

def exactRankTarget : ExactRankTarget Nat PositiveProgram Nat where
  realizes := RealizationBackend.recursive (successorABI.asComputation "one instruction: successor") naturalCodec positiveCodec
  nameRank := id
  programRank := fun p => p.val-1
  equivalent := Eq

def exactRankProfile : Profile ⟨"toy","exact rank selection",none⟩
    (ExactRankTarget Nat PositiveProgram Nat) := ⟨exactRankTarget⟩

def positiveSelect (n : Nat) : PositiveProgram := ⟨n+1, Nat.zero_lt_succ n⟩

def successorRealization :
    Capability.Realization.TypedNumericalRealization successorABI naturalCodec positiveCodec
      positiveSelect where
  index := 1
  checked := rfl
  exact := fun _ => rfl

def exactRankDictionary : ExactRankDictionary exactRankProfile.target where
  select := positiveSelect
  realization := RealizationBackend.recursiveOfNumerical _ successorRealization
  exact := fun _ => by rfl

section
local instance exactRankProvides : Provides exactRankProfile ExactRankDictionary :=
  provide exactRankProfile ExactRankDictionary exactRankDictionary

example : (selectExact exactRankProfile 7).val = 8 := rfl
example : selectExact exactRankProfile 7 = selectExactExplicit exactRankDictionary 7 := rfl
example : exactRankProfile.target.equivalent (exactRankProfile.target.nameRank 7)
    (exactRankProfile.target.programRank (selectExact exactRankProfile 7)) :=
  selectExact_sound exactRankProfile 7
example : successorABI.denote exactRankDictionary.realization.1.index 7 = 8 := rfl
example : exactRankProfile.target.equivalent (exactRankProfile.target.nameRank 7)
    (exactRankProfile.target.programRank ⟨8, by decide⟩) :=
  exactRankDictionary.runExact 7 ⟨8, by decide⟩ rfl
#eval (selectExact exactRankProfile 7).val
#eval successorABI.denote exactRankDictionary.realization.1.index 7
end

-- The same selector contract can demand the exact ABI code directly.
def numericalRankTarget : ExactRankTarget Nat PositiveProgram Nat where
  realizes := RealizationBackend.numerical successorABI naturalCodec positiveCodec
  nameRank := id
  programRank := fun p => p.val-1
  equivalent := Eq

def numericalRankDictionary : ExactRankDictionary numericalRankTarget where
  select := positiveSelect
  realization := successorRealization
  exact := fun _ => rfl

example : numericalRankDictionary.realization.index = 1 := rfl
example : (selectExactExplicit numericalRankDictionary 4).val = 5 := rfl

-- A toy checked object certificate about precisely that instruction.
-- This checker is an example, not a model of PRA.
def certifiedRankTarget : ExactRankTarget Nat PositiveProgram Nat where
  realizes := RealizationBackend.objectCertifiedNumerical successorABI naturalCodec
    positiveCodec (fun p c : Nat => p == c) id
  nameRank := id
  programRank := fun p => p.val-1
  equivalent := Eq

def certifiedRankDictionary : ExactRankDictionary certifiedRankTarget where
  select := positiveSelect
  realization := ⟨successorRealization, ⟨1,rfl⟩⟩
  exact := fun _ => rfl

example : certifiedRankDictionary.realization.2.proof = 1 := rfl
example : (selectExactExplicit certifiedRankDictionary 4).val = 5 := rfl

-- A host selector is a valid exact-rank selector with host-only evidence.
-- It cannot satisfy a different dictionary requiring interpreted code.
def hostRankTarget : ExactRankTarget Nat PositiveProgram Nat where
  realizes := RealizationBackend.host
  nameRank := id
  programRank := fun p => p.val-1
  equivalent := Eq

def hostRankDictionary : ExactRankDictionary hostRankTarget where
  select := positiveSelect
  realization := PUnit.unit
  exact := fun _ => rfl

example : (selectExactExplicit hostRankDictionary 7).val = 8 := rfl

-- An exact spectrum statement or host output map by itself cannot
-- satisfy the exact-rank selector dictionary of an effective profile.
def toyExactMap : Nat → PositiveProgram := positiveSelect
section
local instance hostMapOnly : Provides exactRankProfile
    (fun _ => Nat → PositiveProgram) :=
  provide exactRankProfile (fun _ => Nat → PositiveProgram) toyExactMap
example : True := by
  fail_if_success
    have _ : Provides exactRankProfile ExactRankDictionary := inferInstance
  trivial
end

#print axioms exactRankDictionary
#print axioms numericalRankDictionary
#print axioms certifiedRankDictionary
#print axioms hostRankDictionary
#print axioms Capability.Calibration.ExactRankSelector.runExact
#print axioms NumericABI.asComputation_deterministic

end OrdinalAnalysis.Adapters.Examples

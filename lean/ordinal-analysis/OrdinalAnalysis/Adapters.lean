import OrdinalAnalysis.Capability

set_option autoImplicit false
namespace OrdinalAnalysis.Adapters

universe u v w x

/-- Names identify a selected adapter, not its validity. The actual
source/weak-base syntax belongs to the target and its capability type. -/
structure AdapterKey where
  theory : String
  analysis : String
  base : Option String

/-- One selected representation and its actual typed data. Two analyses
of the same theory can have different keys or different targets. -/
structure Profile (key : AdapterKey) (Target : Type u) where
  target : Target

/-- A real dictionary of the specified contract for the selected
profile, not a Boolean or registry lookup. Register instances locally
or in an explicit scope; no global theory-name search is provided. -/
class Provides {key : AdapterKey} {Target : Type u}
    (profile : Profile key Target) (Contract : Target → Sort v) where
  witness : Contract profile.target

@[instance_reducible] def provide {key : AdapterKey} {Target : Type u}
    (profile : Profile key Target) (Contract : Target → Sort v)
    (witness : Contract profile.target) : Provides profile Contract :=
  ⟨witness⟩

def evidence {key : AdapterKey} {Target : Type u}
    (profile : Profile key Target) (Contract : Target → Sort v)
    [D : Provides profile Contract] : Contract profile.target :=
  D.witness

/-- Explicit dictionary form. Its comparator is actual function data,
and the accompanying exactness law lives in DecisionOps. -/
def compareExplicit {Code : Type u} {O : Order Code}
    (D : DecisionOps O) (a b : Code) : Bool :=
  D.lessCheck a b

def compare {Code : Type u} {key : AdapterKey} (profile : Profile key (Order Code))
    [D : Provides profile DecisionOps] (a b : Code) : Bool :=
  compareExplicit D.witness a b

theorem compare_correct {Code : Type u} {key : AdapterKey}
    (profile : Profile key (Order Code)) [D : Provides profile DecisionOps]
    (a b : Code) (ha : profile.target.legal a) (hb : profile.target.legal b) :
    compare profile a b = true ↔ profile.target.before a b :=
  D.witness.lessExact a b ha hb

structure CompilationTarget (Input : Type u) (Output : Input → Type v) where
  admitted : Input → Prop
  valid : (i : Input) → Output i → Prop

abbrev CompilerDictionary {Input : Type u} {Output : Input → Type v}
    (target : CompilationTarget Input Output) :=
  CheckedCompiler Input Output target.admitted target.valid

def compileExplicit {Input : Type u} {Output : Input → Type v}
    {target : CompilationTarget Input Output} (D : CompilerDictionary target)
    (i : Input) : Option (Output i) :=
  D.compile i

def compile {Input : Type u} {Output : Input → Type v} {key : AdapterKey}
    (profile : Profile key (CompilationTarget Input Output))
    [D : Provides profile CompilerDictionary] (i : Input) : Option (Output i) :=
  compileExplicit D.witness i

theorem compile_exact {Input : Type u} {Output : Input → Type v} {key : AdapterKey}
    (profile : Profile key (CompilationTarget Input Output))
    [D : Provides profile CompilerDictionary] (i : Input) :
    (compile profile i).isSome = true ↔ profile.target.admitted i :=
  D.witness.exact i

theorem compile_sound {Input : Type u} {Output : Input → Type v} {key : AdapterKey}
    (profile : Profile key (CompilationTarget Input Output))
    [D : Provides profile CompilerDictionary] (i : Input) (out : Output i)
    (h : compile profile i = some out) : profile.target.valid i out :=
  D.witness.sound i out h

structure FundamentalTarget (Code : Type u) where
  order : Order Code
  isLimit : order.Carrier → Prop

abbrev FundamentalDictionary {Code : Type u} (target : FundamentalTarget Code) :=
  Capability.Notation.FundamentalSequence target.order target.isLimit

def fundamentalExplicit {Code : Type u} {target : FundamentalTarget Code}
    (D : FundamentalDictionary target) (a : target.order.Carrier) (n : Nat) :
    target.order.Carrier :=
  D.sequence a n

def fundamental {Code : Type u} {key : AdapterKey} (profile : Profile key (FundamentalTarget Code))
    [D : Provides profile FundamentalDictionary] (a : profile.target.order.Carrier)
    (n : Nat) : profile.target.order.Carrier :=
  fundamentalExplicit D.witness a n

theorem fundamental_below {Code : Type u} {key : AdapterKey}
    (profile : Profile key (FundamentalTarget Code)) [D : Provides profile FundamentalDictionary]
    (a : profile.target.order.Carrier) (n : Nat) (h : profile.target.isLimit a) :
    profile.target.order.lt (fundamental profile a n) a :=
  D.witness.below a n h

structure TranslationTarget where
  source : Calculus
  target : Calculus
  map : source.Judgment → target.Judgment

abbrev TranslationDictionary (target : TranslationTarget) :=
  Capability.Derivation.SyntacticProofTranslation target.source target.target target.map

def translateExplicit {target : TranslationTarget} (D : TranslationDictionary target)
    (p : target.source.Proof) (j : target.source.Judgment) : target.target.Proof :=
  D.transform p j

def translate {key : AdapterKey} (profile : Profile key TranslationTarget)
    [D : Provides profile TranslationDictionary]
    (p : profile.target.source.Proof) (j : profile.target.source.Judgment) :
    profile.target.target.Proof :=
  translateExplicit D.witness p j

theorem translate_sound {key : AdapterKey} (profile : Profile key TranslationTarget)
    [D : Provides profile TranslationDictionary] (p : profile.target.source.Proof)
    (j : profile.target.source.Judgment) (h : profile.target.source.accepts p j) :
    profile.target.target.accepts (translate profile p j) (profile.target.map j) :=
  D.witness.sound p j h

structure ProofFamilyTarget (Index : Type u) (Formula : Type v) (Proof : Type w) where
  accepts : Proof → Formula → Prop
  formula : Index → Formula

abbrev ProofProducerDictionary {Index : Type u} {Formula : Type v} {Proof : Type w}
    (target : ProofFamilyTarget Index Formula Proof) :=
  Capability.Derivation.UniformProofFamily target.accepts target.formula

/-- Only a UniformProofFamily (actual data producer) can implement this
operation. A Prop-valued ProofFamily or HostCompleteness does not supply
this dictionary automatically, and executability in a specified language
is still a separate numerical realization contract. -/
def produceProofExplicit {Index : Type u} {Formula : Type v} {Proof : Type w}
    {target : ProofFamilyTarget Index Formula Proof} (D : ProofProducerDictionary target)
    (i : Index) : Proof :=
  D.produce i

def produceProof {Index : Type u} {Formula : Type v} {Proof : Type w} {key : AdapterKey}
    (profile : Profile key (ProofFamilyTarget Index Formula Proof))
    [D : Provides profile ProofProducerDictionary] (i : Index) : Proof :=
  produceProofExplicit D.witness i

theorem produceProof_sound {Index : Type u} {Formula : Type v} {Proof : Type w}
    {key : AdapterKey} (profile : Profile key (ProofFamilyTarget Index Formula Proof))
    [D : Provides profile ProofProducerDictionary] (i : Index) :
    profile.target.accepts (produceProof profile i) (profile.target.formula i) :=
  D.witness.accepted i

/-- An independently fixed typed selection problem and interpreter. -/
structure ExactRankTarget (Name : Type u) (Program : Type v) (Rank : Type w) where
  realizes : (Name → Program) → Sort x
  nameRank : Name → Rank
  programRank : Program → Rank
  equivalent : Rank → Rank → Prop

abbrev ExactRankDictionary {Name : Type u} {Program : Type v} {Rank : Type w}
    (target : ExactRankTarget.{u,v,w,x} Name Program Rank) :=
  Capability.Calibration.ExactRankSelector target.realizes
    target.nameRank target.programRank target.equivalent

/-- Transparent access to the typed output of the selected dictionary.
Its code and interpreter law remain in the dictionary; this projection
alone is not a certified machine evaluator. -/
def selectExactExplicit {Name : Type u} {Program : Type v} {Rank : Type w}
    {target : ExactRankTarget.{u,v,w,x} Name Program Rank}
    (D : ExactRankDictionary target) (n : Name) : Program := D.select n

def selectExact {Name : Type u} {Program : Type v} {Rank : Type w} {key : AdapterKey}
    (profile : Profile key (ExactRankTarget.{u,v,w,x} Name Program Rank))
    [D : Provides profile ExactRankDictionary] (n : Name) : Program :=
  selectExactExplicit D.witness n

theorem selectExact_sound {Name : Type u} {Program : Type v} {Rank : Type w}
    {key : AdapterKey} (profile : Profile key (ExactRankTarget.{u,v,w,x} Name Program Rank))
    [D : Provides profile ExactRankDictionary] (n : Name) :
    profile.target.equivalent (profile.target.nameRank n)
      (profile.target.programRank (selectExact profile n)) := D.witness.exact n

end OrdinalAnalysis.Adapters

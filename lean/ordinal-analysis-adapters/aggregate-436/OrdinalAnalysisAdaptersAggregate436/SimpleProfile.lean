import OrdinalAnalysis.AggregateSimple
import OrdinalAnalysis.Adapters

/-! A separate host-level profile for the actual simple-typed
aggregate order. It is not a Z_k ordinal-analysis instance. -/
set_option autoImplicit false
namespace OrdinalAnalysisAdaptersAggregate436.SimpleProfile
open OrdinalAnalysis OrdinalAnalysis.Adapters
open OrdinalAnalysis.Aggregate.Simple

abbrev Carrier := (Aggregate.full algebra.{0} root (fun f=>f emptyEnv)).Carrier
abbrev FormationTree := Aggregate.Tree formation root

structure Target where
  order : Order Carrier
  cut : Nat → Carrier → Prop

def target : Target :=
  ⟨Aggregate.order algebra root (fun f=>f emptyEnv),
    Aggregate.cutoff algebra root (fun f=>f emptyEnv)⟩

def profile : Profile ⟨"ordinary relational orders","simply typed Orbit aggregate (host)",none⟩ Target :=
  ⟨target⟩

/-- Binds the generation witness's exact stage order and cutoff
predicate to the selected profile's order. The generic realization
contracts remain separate. -/
structure GenerationDictionary (T : Target) where
  generated : Capability.Notation.AggregateOperatorGeneration algebra.{0} root
    FormationTree (algebra.evaluateTree) (fun f=>f emptyEnv) (fun f=>f emptyEnv)
  orderExact : T.order = target.order
  cutExact : T.cut = target.cut

noncomputable def generationDictionary : GenerationDictionary profile.target :=
  ⟨generation,rfl,rfl⟩

theorem hostWF : WellFoundedSpec profile.target.order :=
  ⟨InvImage.wf Subtype.val fullWF⟩

theorem initialCuts : Capability.Notation.InitialSegmentExhaustion profile.target.order profile.target.cut :=
  Aggregate.initialCuts algebra root (fun f=>f emptyEnv)

@[instance_reducible] noncomputable def generationProvides : Provides profile GenerationDictionary :=
  provide profile GenerationDictionary generationDictionary

@[instance_reducible] def wfProvides : Provides profile (fun T=>WellFoundedSpec T.order) :=
  provide profile _ hostWF

@[instance_reducible] def cutsProvides : Provides profile (fun T=>Capability.Notation.InitialSegmentExhaustion T.order T.cut) :=
  provide profile _ initialCuts

#print axioms generationDictionary
#print axioms hostWF
#print axioms initialCuts
end OrdinalAnalysisAdaptersAggregate436.SimpleProfile

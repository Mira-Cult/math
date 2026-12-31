import OrdinalAnalysisAdaptersGoodsteinMathlib436.MarkerPR
import OrdinalAnalysisAdaptersPA436.EpsilonZero
import OrdinalAnalysis.Adapters

/-! Actual capability dictionaries for the positive moves of the literal
Goodstein run. These belong to the Goodstein application, not to all
arbitrary proof reductions of PA. -/
set_option autoImplicit false
set_option warningAsError true
namespace OrdinalAnalysisAdaptersGoodsteinMathlib436
open OrdinalAnalysis OrdinalAnalysis.Adapters
open OrdinalProperties.Goodstein
open OrdinalAnalysisAdaptersPA436
open BeeperPA.Ordinal

/-- A state names an initial natural input and a position in its run. -/
abbrev State := Nat × Nat
def valid (_ : State) : Prop := True
def step (t s : State) : Prop :=
  t = (s.1,s.2+1) ∧ 0 < run s.1 s.2
def quote (s : State) : RawE0 := rawMarker s.1 s.2

theorem descentLegal : Capability.Reduction.DescentLegal valid e0Order quote :=
  fun s _ => rawMarkerCNF s.1 s.2

theorem descentStrict : Capability.Reduction.DescentStrict valid step e0Order quote := by
  rintro s t _ _ ⟨rfl,h⟩
  exact strictRawStep s.1 s.2 h

def descent : Capability.Reduction.DescentSpec valid step e0Order :=
  ⟨quote,descentLegal,descentStrict⟩

theorem allPositionsWF : WellFounded step := by
  let f : State → e0Order.Carrier := fun s => ⟨quote s,descentLegal s trivial⟩
  exact Subrelation.wf (fun h => descentStrict _ _ trivial trivial h)
    (InvImage.wf f e0WellOrdered.wf.wf)

theorem rootedAccessibility (n : Nat) :
    Capability.Reduction.RootedAccessibility step (n,0) :=
  ⟨allPositionsWF.apply _⟩

def profile : Profile ⟨"PA", "literal Goodstein application", none⟩ Unit := ⟨()⟩
abbrev Dictionary (_ : Unit) := Capability.Reduction.DescentSpec valid step e0Order
instance providesDescent : Provides profile Dictionary := provide _ _ descent

example : Provides profile Dictionary := inferInstance
#print axioms descentLegal
#print axioms descentStrict
#print axioms descent
#print axioms allPositionsWF
#print axioms rootedAccessibility
#print axioms providesDescent
end OrdinalAnalysisAdaptersGoodsteinMathlib436

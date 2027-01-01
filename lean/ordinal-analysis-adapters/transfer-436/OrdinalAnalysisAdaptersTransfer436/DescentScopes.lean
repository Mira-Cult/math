import OrdinalAnalysis.Scoped
import OrdinalAnalysisAdaptersTransfer436.CNFTransfer
import OrdinalAnalysisAdaptersTransfer436.ClockTransfer
import OrdinalAnalysisAdaptersTransfer436.MarkerRestrictions
import OrdinalAnalysisAdaptersTransfer436.CollapseTransfer
import OrdinalAnalysisAdaptersTransfer436.CollapseProgram
import OrdinalAnalysisAdaptersTransfer436.LaverTransfer
import OrdinalAnalysisAdaptersTransfer436.BuchholzReduction

/-!
# Selecting rules, restrictions and decreasing labels

Search terms · Buchholz–Wainer steps | fixed index | lower cone | single battle |
closed opening | receipt chart | one-digit extension | descent serialization

The rule systems are benchmarks. A decreasing label need not equal the
rank of the source. Even on the same notation, family and label scopes
can differ, for example a fixed grade and width versus the union clock.
-/
set_option autoImplicit false
noncomputable section
namespace OrdinalAnalysisAdapters.Descents
open OrdinalAnalysis OrdinalAnalysis.Scoped
open OrdinalAnalysisAdaptersArithmetic436.PrimitiveRecursive
open OrdinalAnalysisAdapters436
open OrdinalAnalysisAdaptersPA436
open OrdinalAnalysisAdaptersBuchholzProof436

def key : Adapters.AdapterKey := ⟨"reduction benchmark", "legal rules and labels", none⟩

structure Family where
  I : Type
  S : Type
  rules : RuleFamily I S
  ok : Capability.Reduction.AllLegalFamily rules

namespace Family
variable (f : Family)
abbrev Site (I S : Type) := Scope (RuleFamily I S) (I → S → Prop) Unmeasured
def site : Site f.I f.S :=
  ⟨.benchmark, f.rules, f.rules.legal, .unmeasured, .host, none⟩

variable {I S : Type}
abbrev Roots (s : Site I S) := Capability.Reduction.FamilyRootLegal s.presentation
abbrev Closed (s : Site I S) := Capability.Reduction.FamilyMoveClosed s.presentation
abbrev Every (s : Site I S) := Capability.Reduction.FamilyAllStatesWF s.presentation

instance roots : At f.site key (Fixed f.site Roots) := install _ _ _ f.ok.rootLegal
instance closed : At f.site key (Fixed f.site Closed) := install _ _ _ f.ok.closed
instance every : At f.site key (Fixed f.site Every) := install _ _ _ f.ok.wf
end Family

def cnfFamily (b : Option BeeperPA.Ordinal.RawE0) : Family :=
  ⟨_, _, CNF.family b, CNF.allLegal b⟩

def battles : Family :=
  ⟨_, _, Reduction.rounds, Reduction.roots, Reduction.closed, Reduction.allStates⟩

def board : Family :=
  ⟨_, _, ClosedOpening.closedFamily, ClosedOpening.actualAllLegal⟩

def receipts (g : Nat) : Family :=
  ⟨_, _, MarkerRestrictions.charts g, MarkerRestrictions.roots g,
    MarkerRestrictions.closed g, MarkerRestrictions.allStates g⟩

def histories (g : Nat) : Family :=
  ⟨_, _, CollapseTransfer.histories g, CollapseTransfer.root g,
    CollapseTransfer.closed g, CollapseTransfer.allStates g⟩

structure Restriction where
  I : Type
  S : Type
  large : RuleFamily I S
  small : RuleFamily I S
  ok : Capability.Reduction.StructuralRestriction large small

namespace Restriction
variable (r : Restriction)
abbrev Site (I S : Type) := Scope (RuleFamily I S × RuleFamily I S) (I → S → Prop) Unmeasured
def site : Site r.I r.S :=
  ⟨.benchmark, (r.large, r.small), r.small.legal, .unmeasured, .host, none⟩

variable {I S : Type}
abbrev Same (s : Site I S) := Capability.Reduction.RestrictionSameRoot s.presentation.1 s.presentation.2
abbrev Subset (s : Site I S) := Capability.Reduction.RestrictionLegalSubset s.presentation.1 s.presentation.2
abbrev Moves (s : Site I S) := Capability.Reduction.RestrictionStepSubset s.presentation.1 s.presentation.2

instance same : At r.site key (Fixed r.site Same) := install _ _ _ r.ok.rootSame
instance subset : At r.site key (Fixed r.site Subset) := install _ _ _ r.ok.legalSubset
instance moves : At r.site key (Fixed r.site Moves) := install _ _ _ r.ok.stepSubset
end Restriction

def lowerCone (b : Option BeeperPA.Ordinal.RawE0) (k : Nat) : Restriction :=
  ⟨_, _, CNF.family b, CNF.fixed b k, CNF.restriction b k⟩
def opening : Restriction :=
  ⟨_, _, ClosedOpening.rawFamily, ClosedOpening.closedFamily, ClosedOpening.actualRestriction⟩
open MarkerRestrictions in
def openingChart : Restriction :=
  ⟨_, _, charts 0, openingCharts, chartRoot, chartSubset, chartMoves⟩
open MarkerRestrictions in
def openingMarker : Restriction :=
  ⟨_, _, markers, openingMarkers, markerRoot, markerSubset, markerMoves⟩

structure Label where
  S : Type
  A : Type
  valid : S → Prop
  step : S → S → Prop
  order : Order A
  label : Capability.Reduction.DescentSpec valid step order

namespace Label
variable (l : Label)
/-- Host requests fix the actual quotation without putting the
legality or decrease proof in the scope. -/
structure Shape where
  S : Type
  A : Type
  valid : S → Prop
  step : S → S → Prop
  order : Order A
  quote : S → A

def shape : Shape := ⟨l.S, l.A, l.valid, l.step, l.order, l.label.quote⟩
abbrev Site := Scope Shape (Type) Unmeasured
def site : Site := ⟨.benchmark, l.shape, {s // l.valid s}, .unmeasured, .host, none⟩

abbrev ExistsLabel (s : Site) := Capability.Reduction.HostDescentLabelExists
  s.presentation.valid s.presentation.step s.presentation.order
abbrev Spec (s : Site) := Capability.Reduction.DescentSpec
  s.presentation.valid s.presentation.step s.presentation.order
abbrev Legal (s : Site) := Capability.Reduction.DescentLegal
  s.presentation.valid s.presentation.order s.presentation.quote
abbrev Strict (s : Site) := Capability.Reduction.DescentStrict
  s.presentation.valid s.presentation.step s.presentation.order s.presentation.quote

instance existsLabel : At l.site key (Fixed l.site ExistsLabel) := install _ _ _ ⟨l.label⟩
instance spec : At l.site key (Fixed l.site Spec) := install _ _ _ l.label
instance legal : At l.site key (Fixed l.site Legal) := install _ _ _ l.label.legal
instance strict : At l.site key (Fixed l.site Strict) := install _ _ _ l.label.strict

theorem selectedQuote : (Scoped.read l.site key Spec).quote = l.label.quote := rfl
end Label

def power (b : Option BeeperPA.Ordinal.RawE0) : Label :=
  ⟨_, _, _, _, _, CNF.descent b⟩
def hydra : Label := ⟨_, _, _, _, _, Reduction.descent⟩
def literal : Label := ⟨_, _, _, _, _, ClockTransfer.descent⟩
def address : Label := ⟨_, _, _, _, _, LaverTransfer.descent⟩
def term (g d : Nat) : Label := ⟨_, _, _, _, _, CollapseTransfer.descent g d⟩
def index (g d : Nat) : Label := ⟨_, _, _, _, _, CollapseProgram.descent g d⟩

/-- A numerical claim applies to the whole input type of the codec.
In particular the CNF label program works outside the selected cut. -/
structure Interface where
  system : Label
  input : CodeEncoding system.S
  output : CodeEncoding system.A
  tagged : CodeEncoding (Option system.A)
  interpreter : ComputationPresentation

abbrev Port := Scope Interface (Type) Unmeasured
abbrev Typed (s : Port) := Capability.Realization.NumericalDescentLabel
  s.presentation.system.label abi s.presentation.input s.presentation.output
abbrev Raw (s : Port) := Capability.Realization.RawNumericalDescentLabel
  s.presentation.system.label abi s.presentation.input s.presentation.tagged
abbrev Graph (s : Port) := Capability.Realization.EffectiveDescentLabel
  s.presentation.system.label s.presentation.interpreter s.presentation.input s.presentation.output

structure Program where
  data : Interface
  typed : Capability.Realization.NumericalDescentLabel data.system.label abi data.input data.output
  raw : Capability.Realization.RawNumericalDescentLabel data.system.label abi data.input data.tagged
  graph : Capability.Realization.EffectiveDescentLabel data.system.label data.interpreter data.input data.output

namespace Program
variable (p : Program)
def onStates : Port := ⟨.benchmark, p.data, p.data.system.S, .unmeasured, .numeric abi, none⟩
def onCodes : Port := ⟨.benchmark, p.data, Nat, .unmeasured, .numeric abi, none⟩
def onGraph : Port :=
  ⟨.benchmark, p.data, p.data.system.S, .unmeasured, .machine p.data.interpreter, none⟩

instance states : At p.onStates key (Fixed p.onStates Typed) := install _ _ _ p.typed
instance codes : At p.onCodes key (Fixed p.onCodes Raw) := install _ _ _ p.raw
instance effective : At p.onGraph key (Fixed p.onGraph Graph) := install _ _ _ p.graph
end Program

def powerCode (b : Option BeeperPA.Ordinal.RawE0) : Program :=
  ⟨⟨power b, _, _, _, _⟩, CNF.numericalLabel b, CNF.rawLabel b, CNF.effectiveLabel b⟩
def literalCode : Program :=
  ⟨⟨literal, _, _, _, _⟩, ClockTransfer.numericLabel, ClockTransfer.rawLabel, ClockTransfer.effectiveLabel⟩
def addressCode : Program :=
  ⟨⟨address, _, _, _, _⟩, LaverTransfer.numericalDescent, LaverTransfer.rawDescent, LaverTransfer.effectiveDescent⟩
def markerCode (g d : Nat) : Program :=
  ⟨⟨index g d, _, _, _, _⟩, CollapseProgram.numericalDescent g d, CollapseProgram.rawDescent g d,
    CollapseProgram.effectiveDescent g d⟩

end OrdinalAnalysisAdapters.Descents

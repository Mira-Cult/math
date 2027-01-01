import OrdinalAnalysisAdaptersTransfer436.StrengthScopes
import OrdinalAnalysisAdaptersTransfer436.ExecutionScopes
import OrdinalAnalysisAdaptersTransfer436.MarkerLaunch
import OrdinalAnalysisAdaptersTransfer436.ClockTransfer

/-!
# Stock serial accumulators and local launch laws

Search terms · paired checker | run01 | finite ceiling | marker quote |
one internal action | static guard width | physical source step

The tagged source carries its own finite ceiling. The numerical laws apply
even to malformed inputs. The false singleton is needed for the special
seed interpretation, and physical readings require ready prefixes. The WO
front ends instead take a comparison and a proof. A local launch law
requires a matching current view at a reachable instruction. No bound on
ordinal rank or placement of a whole reader follows.
-/
set_option autoImplicit false
noncomputable section
namespace OrdinalAnalysisAdapters.Drivers
open OrdinalAnalysis OrdinalAnalysis.Scoped OrdinalAnalysis.Operational
open OrdinalAnalysisAdapters.Execution (Lane)
open OrdinalAnalysisAdapters436
open StrengthSelection (omegaStock)

def key : Adapters.AdapterKey := ⟨"Stock", "Paired accumulator", none⟩

namespace Paired
open StockDriver Capability.Realization
open OrdinalAnalysisAdaptersArithmetic436.PrimitiveRecursive

abbrev Raw := Scope (Machine sig × MachineEncoding sig Nat) Type Unmeasured
def inputs (A : Type) : Raw :=
  ⟨.component omegaStock, (driver,encoding), A, .unmeasured, .numeric abi, none⟩

abbrev Compile (s : Raw) := NumericalCompile s.presentation.1 abi s.presentation.2
abbrev Init (s : Raw) := NumericalInit s.presentation.1 abi s.presentation.2
abbrev View (s : Raw) := NumericalView s.presentation.1 abi s.presentation.2
abbrev Update (s : Raw) := NumericalUpdate s.presentation.1 abi s.presentation.2
instance compile : At (inputs Nat) key (Fixed (inputs Nat) Compile) := install _ _ _ compilePR
instance init : At (inputs Nat) key (Fixed (inputs Nat) Init) := install _ _ _ initPR
instance view : At (inputs Nat) key (Fixed (inputs Nat) View) := install _ _ _ viewPR
abbrev Changes := Nat × Label sig
instance update : At (inputs Changes) key (Fixed (inputs Changes) Update) := install _ _ _ updatePR

structure Mark where
  order : Order Nat
  descent : RankSpec driver order
  compare : Nat → Nat → Bool

open OrdinalAnalysisAdapters.GradedClocks Aperture.Bridge
open Aperture.MarkerAddress Aperture.MarkerAddress.Graph
open FiniteTrace.ClockNative.Parity
def mark : Lane → Mark
  | .clock => ⟨literalHistories, marking _ (.proj 0) (@legal_stage) (@strict_stage),
      literalHistoryDecisions.lessCheck⟩
  | .laver => ⟨LaverTransfer.chart, marking _ liftCodePR (@chartLegal) (@chartStrict),
      fun a b => test (beforeCodePR interface 0) a b == 1⟩
  | .collapse => ⟨numericOrder, marking _ FiniteTrace.ClockNative.Coding.markerCode
      (@collapseLegal) (@collapseStrict), clockNativeDecision.lessCheck⟩

variable (l : Lane)
abbrev Marks := Scope Mark Type Unmeasured
def marked (A : Type) : Marks :=
  ⟨.component omegaStock, mark l, A, .unmeasured, .numeric abi, none⟩
abbrev Quote (s : Marks) := NumericalQuote driver s.presentation.descent abi encoding
abbrev Compare (s : Marks) := NumericalCompare abi encoding s.presentation.compare

def spec : NumericalSpec driver (mark l).descent abi encoding (mark l).compare := by
  cases l
  · exact clockNumerical
  · exact laverNumerical
  · exact collapseNumerical

instance quote : At (marked l Nat) key (Fixed (marked l Nat) Quote) :=
  install _ _ _ (spec l).quote
instance compare : At (marked l (Nat × Nat)) key (Fixed (marked l (Nat × Nat)) Compare) :=
  install _ _ _ (spec l).compare

theorem exactBit (a b : Nat) :
    abi.denote (Scoped.read (marked l (Nat × Nat)) key Compare).index (encoding.compareInput a b) = 1 ↔
    (mark l).order.before a b := by
  rw [(Scoped.read (marked l (Nat × Nat)) key Compare).exact.2 (a,b)]
  rw [← (spec l).compareExact a b]
  cases h : (mark l).compare a b <;> simp [marked,h]
end Paired

namespace Check
abbrev Site (σ : Signature) := Scope (Target σ × (σ.Source → Bool)) (σ.Source → Prop) Unmeasured
def site {σ : Signature} (t : Target σ) (test : σ.Source → Bool) : Site σ :=
  ⟨.component omegaStock, (t,test), t.source, .unmeasured, .host, none⟩
abbrev Exact {σ : Signature} (s : Site σ) :=
  Capability.Derivation.SourceAdmissionExact s.presentation.1 s.presentation.2

open Aperture.Graded.PrimitiveDescent
def paired := site StockDriver.target (fun x => (DescentReview.Read.checkRaw x).isSome)
def clock := site StockReader.goal (fun p => (StockReader.compile p).isSome)
def laver := site NativeCompilation.goal (fun p => (NativeCompilation.compile p).isSome)
instance accepts : At paired key (Fixed paired Exact) := install _ _ _ StockDriver.admission
instance raw : At clock key (Fixed clock Exact) := install _ _ _ StockReader.checkExact
instance native : At laver key (Fixed laver Exact) := install _ _ _ NativeCompilation.checkExact
end Check

def launchKey : Adapters.AdapterKey := ⟨"Stock WO", "Guard width and local instructions", none⟩
namespace Width
open StockReader MarkerLaunch
abbrev Site := Scope (Source → Nat) (Source → Prop) Unmeasured
def observed : Lane → Source → Nat
  | .clock => fun s => ((compile s).map Image.width).getD 0
  | .laver => fun s =>
      (((compile s).bind fun b => chartHeader (GraphReplay.name b.grade b.width [])).map Prod.snd).getD 0
  | .collapse => fun s =>
      (((compile s).bind fun b => collapseHeader (FiniteTrace.ClockNative.mark b.grade b.width [])).map Prod.snd).getD 0
def reader (l : Lane) : Site :=
  ⟨.component omegaStock, observed l, admitted, .unmeasured, .host, none⟩
abbrev Static (s : Site) := Capability.Resource.StaticWidth s.admitted resource s.presentation bound
instance bounded (l : Lane) : At (reader l) launchKey (Fixed (reader l) Static) := by
  apply install
  cases l
  · exact staticWidth
  · exact chartWidth
  · exact collapseWidth

open Aperture.Tier
abbrev Ground := Σ m, Deriv [] m .ground
abbrev Closed := Scope (Ground → Nat) (Ground → Prop) Unmeasured
def tier (g : Nat) : Closed :=
  ⟨.benchmark, fun p => (Factor.program p.2).width, fun p => Factor.used p.2 ≤ g,
    .unmeasured, .host, none⟩
def groundKey : Adapters.AdapterKey := ⟨"Tier", "Closed ground programs", none⟩
abbrev Cost (g : Nat) (s : Closed) := Capability.Resource.StaticWidth s.admitted
  (fun p => Scan.Tower.authored p.2) s.presentation (preGuard g)
instance ground (g : Nat) : At (tier g) groundKey (Fixed (tier g) (Cost g)) :=
  install _ _ _ (ClockTransfer.staticWidth g)
end Width

namespace Local
open MarkerLaunch.Families Capability.Reduction
structure Rules where
  state : Type
  family : RuleFamily Nat state
  label : StockReader.Image → Aperture.KB.Word → state

variable (g : Nat)
def rules : Lane → Rules
  | .clock => ⟨_, CollapseTransfer.histories g, physical⟩
  | .laver => ⟨_, charts g, address⟩
  | .collapse => ⟨_, markers g, term⟩

abbrev Site := Scope Rules (Job → Prop) Unmeasured
def localAt (l : Lane) : Site :=
  ⟨.component omegaStock, rules g l, issued g, .unmeasured, .host, none⟩
abbrev start (s : Site) (q : Job) := s.presentation.label q.2 (first q)
abbrev Launch (s : Site) :=
  FamilyLaunchLegal s.presentation.family s.admitted width (start s)
abbrev Includes (s : Site) :=
  FamilyIncludesSourceSteps s.presentation.family s.admitted width (moves s.presentation.label)
variable (l : Lane)
instance launch : At (localAt g l) launchKey (Fixed (localAt g l) Launch) := by
  apply install
  cases l
  · exact clockLaunch g
  · exact laverLaunch g
  · exact collapseLaunch g
instance includes : At (localAt g l) launchKey (Fixed (localAt g l) Includes) := by
  apply install
  cases l
  · exact clockSteps g
  · exact laverSteps g
  · exact collapseSteps g

/-- Every source in the local domain has an actual first edge. -/
theorem firstEdge (q : Job) (h : issued g q) :
    ∃ t, (rules g l).family.step (width q) t (start (localAt g l) q) := by
  obtain ⟨t,e⟩ := nonempty (rules g l).label q
  exact ⟨t, Scoped.read (localAt g l) launchKey Includes q _ t h
    (Scoped.read (localAt g l) launchKey Launch q h) e⟩
end Local
end OrdinalAnalysisAdapters.Drivers
open OrdinalAnalysis OrdinalAnalysis.Scoped OrdinalAnalysisAdapters.Drivers
open Aperture.Graded.PrimitiveDescent StockDriver
theorem OrdinalAnalysisAdapters.Drivers.validOutsideLaunch (g : Nat) :
    Check.paired.presentation.2 (Walk.input g .botL) = true ∧ ¬ bad (Walk.input g .botL) := by
  refine ⟨(Scoped.read Check.paired key Check.Exact _).mpr ?_, ?_⟩
  · exact (admitted_iff g .botL).mpr rfl
  · intro h
    have no := (bad_fixed g .botL).mp h
    cases no

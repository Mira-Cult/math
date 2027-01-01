import OrdinalAnalysis.Scoped
import OrdinalAnalysisAdaptersTransfer436.MarkerLaunch
import ReaderCapabilities
import OrdinalAnalysisAdaptersTransfer436.CNFTransfer
import OrdinalAnalysisAdaptersTransfer436.BuchholzReduction

/-!
# Reply gates, physical quotes and accessibility at a specified root

Search terms · limit children | diagonal address | cofinal siblings |
fixed marker | graph replay | rooted accessibility | parameter-free dispatch

The checked chart answer actually computes and validates a receipt.
The rank comparison on chart addresses refers to the physical replay,
whose update agrees with the checked update by chartUpdate_exact.
All quotes are order labels. No ordinal measurement or bound is used.
-/
set_option autoImplicit false
noncomputable section
namespace OrdinalAnalysisAdapters.Replies
open OrdinalAnalysis OrdinalAnalysis.Scoped OrdinalAnalysis.Operational
open OrdinalAnalysisAdapters436.GraphReplay OrdinalAnalysisAdapters436.MarkerLaunch
open Aperture.KB (Word)
open StockSponsor.Graph (index gateWord)
open FiniteTrace.ClockNative (mark fixedMarkerOrder)

def key : Adapters.AdapterKey := ⟨"physical graph replay", "legal prefixes", none⟩

structure Board (A : Type) where
  goal : Target sig
  run : Machine sig
  names : Order A
  label : Word → A
  ask : Word → Word → Prop

abbrev Site (A : Type) :=
  Scope (Board A) ((Word → Prop) × (Word → Word → Prop)) Unmeasured

def site {A : Type} (b : Board A) : Site A :=
  ⟨.benchmark, b, (b.run.valid, b.run.invariant), .unmeasured, .host, none⟩

variable (g d : Nat)
def literal := site (A := Nat)
  ⟨target g d, machine g d, GradedClocks.literalHistories, index g d, limit g d⟩
def diagonal := site (A := Nat)
  ⟨target g d, machine g d, chart, name g d, limit g d⟩
def verified := site (A := Nat)
  ⟨chartTarget g d, chartMachine g d, chart, name g d, limit g d⟩
def fixedMarker := site
  ⟨target g d, machine g d, fixedMarkerOrder g d, mark g d, limit g d⟩

variable {A : Type}
abbrev Reply (s : Site A) := Capability.Reduction.LimitReplyLegal
  s.presentation.goal s.presentation.run s.presentation.ask
abbrev Realized (s : Site A) := Capability.Reduction.LimitChildRealized
  s.presentation.goal s.presentation.run s.presentation.ask child
abbrev Decrease (s : Site A) := Capability.Reduction.LimitChildDecreases
  s.presentation.goal s.presentation.run s.presentation.names s.presentation.label
  s.presentation.ask child
abbrev Grow (s : Site A) := Capability.Reduction.LimitChildrenIncreasing
  s.presentation.goal s.presentation.run s.presentation.names.before s.presentation.label
  s.presentation.ask Nat.lt child
abbrev Cofinal (s : Site A) := Capability.Reduction.LimitChildrenCofinal
  s.presentation.goal s.presentation.run s.presentation.names.before s.presentation.label
  s.presentation.ask child
abbrev Legal (s : Site A) := Capability.Reduction.QuoteLegality
  s.presentation.run s.presentation.names s.presentation.label
abbrev Descend (s : Site A) := Capability.Reduction.StrictMachineDescent
  s.presentation.run s.presentation.names s.presentation.label

abbrev Has (s : Site A) (C : Site A → Prop) := At s key (Fixed s C)
instance directReply : Has (literal g d) Reply := install _ _ _ (limitReply g d)
instance directChild : Has (literal g d) Realized := install _ _ _ (limitChild g d)
instance directDecrease : Has (literal g d) Decrease := install _ _ _ (decreasing g d)
instance directGrow : Has (literal g d) Grow := install _ _ _ (increasing g d)
instance directCofinal : Has (literal g d) Cofinal := install _ _ _ (cofinal g d)
instance directLegal : Has (literal g d) Legal := install _ _ _ (quoteLegality g d)
instance directDescent : Has (literal g d) Descend := install _ _ _ (strictMachineDescent g d)
instance checkedReply : Has (verified g d) Reply := install _ _ _ (chartReply g d)
instance checkedChild : Has (verified g d) Realized := install _ _ _ (chartChild g d)
instance diagonalDecrease : Has (diagonal g d) Decrease := install _ _ _ (chartDecrease g d)
instance diagonalGrow : Has (diagonal g d) Grow := install _ _ _ (chartIncreasing g d)
instance diagonalCofinal : Has (diagonal g d) Cofinal := install _ _ _ (chartCofinal g d)
instance diagonalLegal : Has (diagonal g d) Legal := install _ _ _ (chartLegal g d)
instance diagonalDescent : Has (diagonal g d) Descend := install _ _ _ (chartStrict g d)
instance markerLegal : Has (fixedMarker g d) Legal := install _ _ _ (collapseLegal g d)
instance markerDescent : Has (fixedMarker g d) Descend := install _ _ _ (collapseStrict g d)

/-- At every positive width there is an actual waiting port. The two
machines deliver the identical requested child and its address decreases. -/
theorem gate (n : Nat) :
    let b := (diagonal g (d+1)).presentation
    let c := (verified g (d+1)).presentation
    b.run.update gateWord (.answer gateWord n) = some (gateWord ++ [n]) ∧
    c.run.update gateWord (.answer gateWord n) = some (gateWord ++ [n]) ∧
    b.names.before (b.label (gateWord ++ [n])) (b.label gateWord) := by
  obtain ⟨i,w,l⟩ := liveLimit g d
  exact ⟨Scoped.read (literal g (d+1)) key Realized [] gateWord gateWord n i w l,
    Scoped.read (verified g (d+1)) key Realized [] gateWord gateWord n i w l,
    Scoped.read (diagonal g (d+1)) key Decrease [] gateWord gateWord n i w l⟩

namespace Launch
open OrdinalAnalysisAdaptersPA436
open OrdinalAnalysisAdaptersBuchholzProof436
open Aperture.Graded (Edge start clock)
open ParameterFreeReaders
open Aperture.Bridge (PR)

def rootKey : Adapters.AdapterKey := ⟨"operational benchmark", "specified roots", none⟩
abbrev Roots (X I : Type) := Scope (I → X → X → Prop) (I → X) Unmeasured
def roots {X I : Type} (R : I → X → X → Prop) (launch : I → X) : Roots X I :=
  ⟨.benchmark, R, launch, .unmeasured, .host, none⟩
abbrev Accessible {X I : Type} (s : Roots X I) :=
  ∀ i, Capability.Reduction.RootedAccessibility (s.presentation i) (s.admitted i)

def epsilon := roots (fun _ => CNF.move) (CNF.family none).root
def tower := roots (fun _ => Reduction.move) Reduction.rounds.root
def physical := roots (fun p : Nat × Nat => Edge (clock p.1 p.2)) (fun _ => start)
def accepted (g : Nat) :=
  roots (CollapseTransfer.histories g).step (CollapseTransfer.histories g).root

abbrev TypedJob := {t : Term // ∃ a, Typed [] t a}
def dispatched (p : PR 3) :=
  roots (fun _ => Step (Numeric.dispatch p)) (fun t : TypedJob => Config.eval t.val [] .done)

abbrev Law {X I : Type} (s : Roots X I) := At s rootKey (Fixed s Accessible)
instance ordinals : Law epsilon := install _ _ _ (CNF.rooted none)
instance hydras : Law tower := install _ _ _ Reduction.accessible
instance clocks : Law physical := install _ _ _ fun p => GradedClocks.clockRoot p.1 p.2
instance history : Law (accepted g) := install _ _ _ (CollapseTransfer.accessible g)
instance typed (p : PR 3) : Law (dispatched p) :=
  install _ _ _ fun t => t.property.elim fun _ h => ParameterFree.rootAcc p h

end Launch
end OrdinalAnalysisAdapters.Replies

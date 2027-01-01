import OrdinalAnalysis.Scoped
import OrdinalAnalysisAdaptersTransfer436.BattleRank
import OrdinalAnalysisAdaptersTransfer436.BoundedPositions
import OrdinalAnalysisAdaptersTransfer436.HilbertWitnesses
import OrdinalAnalysisAdaptersTransfer436.HilbertJustification

/-!
# Two different atomic supremum problems

Search terms · deterministic BI battle | schedule | Bachmann–Howard
positions | KP benchmark | source family | typed scope | rank calibration

The requests are defined before the instances. Their types determine
the domain of each rank. The independent norm of an object calculus
is outside both requests. A third example fixes the literal PRA base
and its certificate checker.
-/
set_option autoImplicit false
noncomputable section
namespace OrdinalAnalysisAdapters.ScopedExamples
open OrdinalAnalysis OrdinalAnalysis.Scoped
open OrdinalAnalysisAdaptersBuchholzProof436.Reduction
open OrdinalAnalysis.Positions OrdinalAnalysis.Positions.Bounded
open BuchholzOrdinals.Ordinal (cTower)

namespace SingleBattle

def key : Adapters.AdapterKey := ⟨"Π¹₁-CA + BI", "single battle", none⟩

/-- The stored schedule fixes the starting age. There is exactly one
launch for each tower height. The step is the literal hydraStep graph. -/
def game (u : Nat → Nat) : RuleFamily Nat Battle where
  root := launch u
  legal _ := valid
  step _ := move

def request (u : Nat → Nat) :
    Scope (RuleFamily Nat Battle) Type (Measurement Nat Ordinal.{0}) :=
  Scope.measured (.component ArithmeticWitnesses.BarInduction.presentation)
    (game u) ⟨(· ≤ ·), fun i => battleRank ((game u).root i), Ordinal.omega0⟩ .host none

theorem legal (u : Nat → Nat) :
    Capability.Reduction.FamilyRootLegal (request u).presentation :=
  launchValid u

instance dictionary (u : Nat → Nat) :
    Adapters.Provides ((request u).profile key) (Fixed (request u) Supremum) :=
  install _ _ _ (calibrated u)

instance upperDictionary (u : Nat → Nat) :
    At (request u) key (Fixed (request u) Upper) :=
  Scoped.upper (request u) key (show Ordinal.omega0 ≤ Ordinal.omega0 from le_rfl)

instance leastDictionary (u : Nat → Nat) :
    At (request u) key (Fixed (request u) Least) :=
  Scoped.least (request u) key

theorem selected (u : Nat → Nat) :
    Capability.Calibration.SupremumCalibration (· ≤ ·) (launchRank u) Ordinal.omega0 :=
  Scoped.read (request u) key Supremum

theorem selectedUpper (u : Nat → Nat) :
    Capability.Calibration.SupremumUpperBound (· ≤ ·) (launchRank u) Ordinal.omega0 :=
  Scoped.read (request u) key Upper

theorem selectedLeast (u : Nat → Nat) :
    Capability.Calibration.SupremumLeast (· ≤ ·) (launchRank u) Ordinal.omega0 :=
  Scoped.read (request u) key Least

/-- Changing only the ceiling can never turn these ranks into a
calibration of a larger ordinal. -/
theorem ceiling (u : Nat → Nat) (b : Ordinal.{0})
    (h : Capability.Calibration.SupremumCalibration (· ≤ ·) (launchRank u) b) :
    Ordinal.omega0 = b :=
  ceiling_unique (request u) (fun _ => le_rfl) (fun _ _ => le_antisymm) (selected u) b h

/-- Rank transport to the unrestricted move tree already fails at
height zero when the initial stock is zero. -/
theorem differentRank :
    (request (fun _ => 0)).measurement.rank ≠ fun r => treeRank (cTower r) :=
  fun h => firstStrict.ne (congrFun h 0)

theorem component (u : Nat → Nat) (P : JudgmentPresentation) :
    (request u).subject ≠ .theory P := by
  intro h
  cases h

/-- Reusing the same bare rank theorem, key and ceiling does not
suffice to promote the registered component to an object theory. -/
theorem noPromotion (u : Nat → Nat) (P : JudgmentPresentation) :
    ¬ Nonempty (At { request u with subject := .theory P } key
      (Fixed (request u) Supremum)) :=
  no_relabel (fun e => component u P (congrArg Scope.subject e)) key Supremum

end SingleBattle

namespace PositionsBH

def key : Adapters.AdapterKey := ⟨"KP", "Bachmann–Howard benchmark", none⟩

/-- The admitted type contains exactly the legal names. Its members are
not derivations. No object presentation of KP is an input here. -/
def request :
    Scope Presentation Type (Measurement Presentation.bh.names.order.Carrier Ordinal.{0}) :=
  Scope.measured .benchmark .bh
    ⟨(· ≤ ·), fun i => Order.succ (position Presentation.bh.names i),
      ClassicalBuchholz.bachmannHoward⟩ .host none

instance dictionary : Adapters.Provides (request.profile key) (Fixed request Supremum) :=
  install _ _ _ (successorSupremum .bh)

instance upperDictionary : At request key (Fixed request Upper) :=
  Scoped.upper request key (show ClassicalBuchholz.bachmannHoward ≤
    ClassicalBuchholz.bachmannHoward from le_rfl)

instance leastDictionary : At request key (Fixed request Least) :=
  Scoped.least request key

theorem selected :
    Capability.Calibration.SupremumCalibration (· ≤ ·)
      (fun i => Order.succ (position Presentation.bh.names i))
      ClassicalBuchholz.bachmannHoward :=
  Scoped.read request key Supremum

theorem selectedUpper :
    Capability.Calibration.SupremumUpperBound (· ≤ ·)
      (fun i => Order.succ (position Presentation.bh.names i))
      ClassicalBuchholz.bachmannHoward :=
  Scoped.read request key Upper

theorem selectedLeast :
    Capability.Calibration.SupremumLeast (· ≤ ·)
      (fun i => Order.succ (position Presentation.bh.names i))
      ClassicalBuchholz.bachmannHoward :=
  Scoped.read request key Least

theorem benchmark (P : JudgmentPresentation) : request.subject ≠ .theory P := by
  intro h
  cases h

theorem noPromotion (P : JudgmentPresentation) :
    ¬ Nonempty (At { request with subject := .theory P } key (Fixed request Supremum)) :=
  no_relabel (fun e => benchmark P (congrArg Scope.subject e)) key Supremum

end PositionsBH
namespace Primitive
open Aperture.PRA Aperture.PRA.Object HilbertJustification

def key : Adapters.AdapterKey := ⟨"PRA", "successor injectivity", some "PRA"⟩

def request (t u : Tm) :=
  Scope.inBase praBase (.imp (.eq t.succ u.succ) (.eq t u))

instance dictionary (t u : Tm) : At (request t u) key (Fixed (request t u) Literal) :=
  install _ _ _ (praProof t u)

def selected (t u : Tm) :
    Capability.Justification.BaseProof praBase (.imp (.eq t.succ u.succ) (.eq t u)) :=
  Scoped.read (request t u) key Literal

/-- The returned tree passes the actual PRA checker at empty context. -/
theorem accepted (t u : Tm) : (request t u).admitted (selected t u).proof :=
  (selected t u).accepted

/-- A claim of a primitive-recursive producer on a given ABI is a
different request even if the same object proof is involved. -/
theorem noNumericalUpgrade (t u : Tm) (N : NumericABI) :
    ¬ Nonempty (At { request t u with realization := .numeric N } key
      (Fixed (request t u) Literal)) := by
  apply no_relabel
  intro e
  have h : Realization.host = .numeric N := congrArg Scope.realization e
  cases h

end Primitive
end OrdinalAnalysisAdapters.ScopedExamples

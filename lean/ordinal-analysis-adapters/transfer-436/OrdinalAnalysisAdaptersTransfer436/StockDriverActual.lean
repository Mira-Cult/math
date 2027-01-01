import OrdinalAnalysisAdaptersTransfer436.StockDriver
import OriginalSeedRecoder.Transport.DriverRun
import OrdinalAnalysis.Adapters

/-! Actual Rune deterministic accumulator dictionary. Its positive
driver step is accompanied by independently proved physical readiness.
The raw stopped-state predicate is exposed separately: the Rune
target does not encode terminal proof outputs. -/
set_option autoImplicit false
namespace StockDriver
open OrdinalAnalysis OrdinalAnalysis.Operational Capability.Reduction
open Aperture.Graded Aperture.Graded.PrimitiveDescent Aperture.Batch
open Aperture.Code (loop unary)
open OrdinalAnalysisAdapters.GradedClocks

def chosenLabel (_ : Nat) : Label sig := .quiet ()

theorem driverProgress : DriverProgress target driver choose chosenLabel := by
  intro p n _
  simp only [chosen] <;> rfl

def driverSpec : DriverSpec target driver where
  choose := choose
  selectLabel := chosenLabel
  runZero := initialization
  runStep := driverProgress

/-- The driver actually stays in the physical prefix invariant.
This is not a consequence of its total update function. -/
theorem chosenInvariant (p n : Nat) (h : target.contradiction p) :
    driver.invariant p (choose p n) := by
  obtain ⟨g,d,b,e,hb⟩ := StockDriverReady.sourceBodyReady p h
  refine ⟨g,d,b,n,hb _,?_⟩
  rw [chosen,show launch p = Encoded.seed b from e]

theorem chosenValid (p n : Nat) (h : target.contradiction p) :
    driver.valid (choose p n) := by
  obtain ⟨g,d,b,m,ready,e⟩ := chosenInvariant p n h
  exact ⟨g,d,b,m,fun j hj => ready j (Nat.lt_succ_of_lt hj),e⟩

theorem chosenQuietStep (p n : Nat) (h : target.contradiction p) :
    target.step (driver.view (choose p n)) (chosenLabel (choose p n))
      (driver.view (choose p (n+1))) := by
  change parts (choose p (n+1)) = parts (advance (rebuild (parts (choose p n))))
  rw [recover]
  exact congrArg parts (Option.some.inj (driverProgress p n h)).symm

theorem chosenClockLegal (p n : Nat) (h : target.contradiction p) :
    literalHistories.legal (unary seatPR (choose p n)) := by
  obtain ⟨g,d,b,j,hr,e⟩ := chosenValid p n h
  rw [e,seat_exact b j hr]
  exact legal_stage b j hr

theorem chosenClockStrict (p n : Nat) (h : target.contradiction p) :
    literalHistories.before (unary seatPR (choose p (n+1))) (unary seatPR (choose p n)) := by
  obtain ⟨g,d,b,e,hb⟩ := StockDriverReady.sourceBodyReady p h
  have ep : launch p = Encoded.seed b := e
  simp only [chosen,ep,seat_exact b (n+1) (hb (n+1)),seat_exact b n (hb n)]
  exact strict_stage b n (hb (n+1))

/-- The genuine physical terminal condition of the projected encoded
state: blocked or a zero instruction stack. Not a proof finish. -/
def rawTerminal (v : sig.View) : Prop := (decode v.1).2 = 0

theorem invariantLive (p x : Nat) (h : driver.invariant p x) :
    ¬ rawTerminal (driver.view x) := by
  obtain ⟨g,d,b,n,ready,rfl⟩ := h
  change StockDriverReady.liveRegister (run (Encoded.seed b) n)
  exact StockDriverReady.liveAccumulator b n ready

theorem chosenNoRawTerminal (p n : Nat) (h : target.contradiction p) :
    ¬ rawTerminal (driver.view (choose p n)) :=
  invariantLive _ _ (chosenInvariant p n h)

/-- Keep the actual internal action only when the numerical stack is
nonempty. This is a genuine restriction of the Rune total transition,
not RuntimePolicy.all. -/
def physicalPolicy : RuntimePolicy sig where
  allow v l := match l with
    | .quiet _ => decide ((decode v.1).2 ≠ 0)
    | .answer p _ => nomatch p

theorem physicalQuietRetention (g : Nat) :
    PolicyQuietRetention (fixed g) target driver (pack g) physicalPolicy := by
  intro p x _ hi step
  obtain ⟨arm,y,h⟩ := step
  refine ⟨arm,y,h,?_⟩
  change decide ((decode (driver.view x).1).2 ≠ 0) = true
  exact decide_eq_true (invariantLive _ _ hi)

/-- The same proper policy keeps every chosen tick of the actual
paired contradiction driver, after exact admission and physical
readiness, not after assuming a successful run. -/
theorem physicalDriverRetention (g : Nat) :
    PolicyDriverRetention (fixed g) (pack g) physicalPolicy driverSpec := by
  intro p n h
  change decide ((decode (driver.view (choose (Walk.input g p) n)).1).2 ≠ 0) = true
  exact decide_eq_true (chosenNoRawTerminal _ _ (bad_preserved g p h))

/-- An inactive actual accumulator still has a Rune total numerical
step, but the policy refuses it. This witnesses a proper restriction. -/
theorem physicalPolicyRejectsTerminal :
    physicalPolicy.allow (driver.view 0) (.quiet ()) = false ∧
      ∃ y, target.step (driver.view 0) (.quiet ()) y := by
  constructor
  · rfl
  · exact ⟨parts (advance (rebuild (driver.view 0))),rfl⟩

structure PolicyProfileData where
  grade : Nat

def policyProfileKey : OrdinalAnalysis.Adapters.AdapterKey :=
  ⟨"Z_k, k≥2", "paired Stock physical driver policy", none⟩

def policyProfile (g : Nat) : OrdinalAnalysis.Adapters.Profile policyProfileKey PolicyProfileData :=
  ⟨⟨g⟩⟩

@[instance_reducible] def quietRetentionWitness (g : Nat) :
    OrdinalAnalysis.Adapters.Provides (policyProfile g) (fun a =>
      PolicyQuietRetention (fixed a.grade) target driver (pack a.grade) physicalPolicy) :=
  OrdinalAnalysis.Adapters.provide _ _ (physicalQuietRetention g)

@[instance_reducible] def driverRetentionWitness (g : Nat) :
    OrdinalAnalysis.Adapters.Provides (policyProfile g) (fun a =>
      PolicyDriverRetention (fixed a.grade) (pack a.grade) physicalPolicy driverSpec) :=
  OrdinalAnalysis.Adapters.provide _ _ (physicalDriverRetention g)

#print axioms quietRetentionWitness
#print axioms driverRetentionWitness
#print axioms driverProgress
#print axioms chosenInvariant
#print axioms chosenClockStrict
#print axioms chosenNoRawTerminal
#print axioms physicalQuietRetention
#print axioms physicalPolicyRejectsTerminal
#print axioms physicalDriverRetention
end StockDriver

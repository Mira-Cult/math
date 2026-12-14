import PASoundness.Refinement
import TMLib.Stream

/-!
The machine observer is the shared tmlib static transition-word observer,
specialized to single optional binary labels. The physical machine and
the source-side interpretation are unchanged.
-/
namespace PASoundness

open Shared.Beeping Shared.Beeping.Machines

export TMLib.Stream (BitLabels)

namespace BitLabels
export TMLib.Stream.TransitionLabels («at» ofFn at_ofFn)
end BitLabels

abbrev machineWordSystem {n : Nat} (M : Machine n) (labels : BitLabels n) :
    WordEventSystem (Config n) Bool :=
  TMLib.Stream.machineWordSystem M labels

export TMLib.Stream
  (machineWordSystem_run machineWordSystem_event machineWordSystem_physicalBits
   machineWordSystem_finite_support)

/-- Reuse tmlib's conditional implementation certificate at the binary
observer. This declaration does not supply a source/compiler correspondence. -/
abbrev ImplementationCertificate {S : Type} (source : WordEventSystem S Bool)
    {n : Nat} (M : Machine n) :=
  TMLib.Stream.ImplementationCertificate source M

namespace ImplementationCertificate

export TMLib.Stream.ImplementationCertificate
  (mk)

variable {S : Type} {source : WordEventSystem S Bool} {n : Nat} {M : Machine n}

abbrev labels (cert : ImplementationCertificate source M) : BitLabels n :=
  TMLib.Stream.ImplementationCertificate.labels cert

abbrev simulation (cert : ImplementationCertificate source M) :
    WordSegmentSimulation source (machineWordSystem M cert.labels) :=
  TMLib.Stream.ImplementationCertificate.simulation cert

theorem sameOutput (cert : ImplementationCertificate source M) :
    SameOutput source (machineWordSystem M cert.labels) :=
  TMLib.Stream.ImplementationCertificate.sameOutput cert

theorem completeOutput_iff (cert : ImplementationCertificate source M) :
    source.CompleteOutput ↔ (machineWordSystem M cert.labels).CompleteOutput :=
  TMLib.Stream.ImplementationCertificate.completeOutput_iff cert

theorem emitsAtPosition_iff (cert : ImplementationCertificate source M) (k : Nat) (b : Bool) :
    source.EmitsAtPosition k b ↔ (machineWordSystem M cert.labels).EmitsAtPosition k b :=
  TMLib.Stream.ImplementationCertificate.emitsAtPosition_iff cert k b

theorem physicalBits (cert : ImplementationCertificate source M) :
    (machineWordSystem M cert.labels).PhysicalBits :=
  TMLib.Stream.ImplementationCertificate.atMostOnePerStep cert

end ImplementationCertificate

namespace MachineFixtures

/-- Complete literal one-state table. Every transition writes blank and moves
right; the static event map is what distinguishes the following controls. -/
def drift : Machine 1 where
  table := ⟨#v[(⟨false, .right, 0, false⟩, ⟨false, .right, 0, false⟩)]⟩
  start := 0
  blank := false
  startHead := 0

def zeros : BitLabels 1 := BitLabels.ofFn fun _ _ => some false
def ones : BitLabels 1 := BitLabels.ofFn fun _ _ => some true
def silent : BitLabels 1 := BitLabels.ofFn fun _ _ => none

theorem zeros_emit_first_zero :
    (machineWordSystem drift zeros).EmitsAtPosition 0 false := by
  refine ⟨[], rfl, 1, [], ?_⟩
  rfl

theorem silent_prefix (t : Nat) : (machineWordSystem drift silent).emittedPrefix t = [] := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [TMLib.Stream.WordEventSystem.emittedPrefix_succ, ih]
    rw [machineWordSystem_event]; simp [silent]

theorem silent_has_no_position (k : Nat) (b : Bool) :
    ¬ (machineWordSystem drift silent).EmitsAtPosition k b := by
  rintro ⟨pre, _, t, suffix, h⟩
  rw [silent_prefix] at h
  have hlen := congrArg List.length h
  simp at hlen

/-- Identical configurations with a dropped-event map do not implement the
same ordered output. Finite timing invariance does not permit bit deletion. -/
theorem dropped_event_map_rejected :
    ¬ SameOutput (machineWordSystem drift zeros) (machineWordSystem drift silent) := by
  intro h
  exact silent_has_no_position 0 false ((sameOutput_emitsAtPosition h 0 false).mp
    zeros_emit_first_zero)

theorem ones_prefix_excludes_zero (t : Nat) :
    false ∉ (machineWordSystem drift ones).emittedPrefix t := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [TMLib.Stream.WordEventSystem.emittedPrefix_succ]
    simp only [List.mem_append, not_or]
    constructor
    · exact ih
    · rw [machineWordSystem_event]; simp [ones]

theorem ones_never_emit_zero (k : Nat) :
    ¬ (machineWordSystem drift ones).EmitsAtPosition k false := by
  rintro ⟨pre, _, t, suffix, h⟩
  have hz : false ∈ (machineWordSystem drift ones).emittedPrefix t := by
    rw [h]
    simp
  exact ones_prefix_excludes_zero t hz

/-- A changed BIT0/BIT1 map is not a timing change. The underlying hardware
run is identical, yet the ordered stream differs at position zero. -/
theorem flipped_event_map_rejected :
    ¬ SameOutput (machineWordSystem drift zeros) (machineWordSystem drift ones) := by
  intro h
  exact ones_never_emit_zero 0 ((sameOutput_emitsAtPosition h 0 false).mp
    zeros_emit_first_zero)

end MachineFixtures
end PASoundness

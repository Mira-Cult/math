import OrdinalAnalysis.Operational

/-!
# A static checker as an operational source
Search terms · verifier | one host step | checked admission | calibration source

Some calibration laws take an operational target even though they only
refer to its source. Run the actual Boolean checker in one host step on
a given input. Neither the cost of the check nor the process that produced
the certificate is modeled. There are no requests, replies or proof edits.
-/
set_option autoImplicit false
namespace OrdinalAnalysis.StaticVerifier
open Operational

abbrev sig (Input Judgment : Type) : Signature where
  Source := Input
  Judgment := Judgment
  Program := Input
  View := Input × Option Bool
  State := Input × Option Bool
  Arm := Bool
  Port := Empty
  Reply := Empty

variable {Input Judgment : Type} (accepted : Input → Prop) (check : Input → Bool)
  (check_iff : ∀ p, check p = true ↔ accepted p) (conclusion : Input → Judgment)
  (witness : ∃ p, accepted p) (contradiction : Input → Prop)

def verifier : Target (sig Input Judgment) where
  source := accepted
  contradiction := contradiction
  infer p := if check p then some (conclusion p) else none
  ordinaryWitness := by
    obtain ⟨p,h⟩ := witness
    exact ⟨p,conclusion p,h,ite_eq_left ((check_iff p).mpr h)⟩
  typed p q := p = q ∧ accepted p
  enters p v := v = (p,none)
  step v l w := v.2 = none ∧ l = .quiet (check v.1) ∧ w = (v.1,some (check v.1))
  waiting _ _ := False
  owns _ _ _ := False
  legalReply _ _ _ := False
  finished v p := v = (p,some true)
  belongs p v := v.1 = p ∧ (v.2 = none ∨ v.2 = some (check p))
  consumed _ _ := False
  edit _ _ _ := False
  owed _ _ _ := False
  normal p q := p = q ∧ check p = true
  observeEdit _ _ _ _ _ _ _ := False

local notation "T" => verifier accepted check check_iff conclusion witness contradiction

theorem verifies (p : Input) : (T).source p ↔ (T).step (p,none) (.quiet true) (p,some true) := by
  change accepted p ↔ _ ∧ _ ∧ _
  rw [← check_iff]
  exact ⟨fun h => ⟨rfl,congrArg Label.quiet h.symm,by simp [h]⟩,
    fun h => (Label.quiet.inj h.2.1).symm⟩

/-- Regardless of what ordinal is assigned to a proof by the caller,
the checker has no path of length two. -/
theorem terminal {v w u l k} (h : (T).step v l w) : ¬ (T).step w k u := by
  intro next
  have hw := next.1
  rw [h.2.2] at hw
  contradiction

end OrdinalAnalysis.StaticVerifier

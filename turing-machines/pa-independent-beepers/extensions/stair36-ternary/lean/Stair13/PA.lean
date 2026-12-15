import Stair13.Refinement
import Stair28.TwoProtectorPA

namespace Stair13
open TMLib.Generic TMLibPA
open BeeperPA.Spec.PA BeeperPA.Worm
set_option autoImplicit false

/-- The event of the actual thirteen-state table, rooted at all blanks. -/
abbrev NativeEvent (t : Nat) : Prop := native.eventSystem.BeepAt t

theorem splitBeepIff (n : Nat) :
    (split.step (split.run n)).2.beep = true ↔ Stair28.Event n := by
  rw [splitTickExact, ←Stair28.TwoProtectorReturn.target.eventSystem_beep]
  exact Stair28.TwoProtectorPositive.exact_events n

theorem nativeClockBeep (n : Nat) : NativeEvent (mu n) ↔ Stair28.Event n := by
  have l := (localRefinement _ (splitCovered n)).1
  have n0 : 0 < flightLength (split.run n) := by omega
  change native.eventSystem.BeepAt (mu n) ↔ _
  rw [native.eventSystem_beep]
  have h := exactInterval n 0 n0
  simpa [splitBeepIff] using h

theorem muStrict {n k : Nat} (lt : n < k) : mu n < mu k := by
  have z := muMono (show n+1 ≤ k by omega)
  have v := (muStep n).1
  omega

/-- Existing positive/zero word dynamics, measured at the actual ternary
transitions. No identification of numerical source and target clocks is made. -/
def schedule13 : PaddedSchedule NativeEvent where
  word := Stair28.schedule.word
  time := fun k => mu (Stair28.schedule.time k)
  raising := fun k => muStrict (Stair28.schedule.raising k)
  sizePaid := fun k => Nat.le_trans (Stair28.schedule.sizePaid k) (muGe _)
  positiveStep := Stair28.schedule.positiveStep
  positiveQuiet := by
    intro k hp t start stop beep
    have q := Stair28.schedule.positiveQuiet k hp
    have z : ∀ n, Stair28.schedule.time k ≤ n → n < Stair28.schedule.time (k+1) →
        (split.step (split.run n)).2.beep ≠ true := by
      intro n lower upper m
      exact q n lower upper ((splitBeepIff n).1 m)
    exact clockQuiet z t start stop ((native.eventSystem_beep t).1 beep)
  zeroEvent := by
    intro k hz
    obtain ⟨n,h,hh,ev⟩ := Stair28.schedule.zeroEvent k hz
    exact ⟨mu n,muMono h,muStrict hh,(nativeClockBeep n).2 ev⟩

/-- The paid cubic clock is multiplied by four, the actual maximum flight
length. The logical restart shape and protected source word do not change. -/
def cost13 : schedule13.CostedRestart where
  offset := Stair28.paidRestart.offset
  pad := Stair28.paidRestart.pad
  coeff := 4 * Stair28.paidRestart.coeff
  degree := Stair28.paidRestart.degree
  restart := Stair28.paidRestart.restart
  stepBudget := by
    intro k
    let D := Stair28.paidRestart
    let s₀ := Stair28.schedule.time k
    let s₁ := Stair28.schedule.time (k+1)
    have advance : s₀ < s₁ := Stair28.schedule.raising k
    have old := Stair28.paidRestart.stepBudget k
    let p := (wormSize (Stair28.schedule.word k)+3)^D.degree
    change s₁ ≤ s₀+D.coeff*p at old
    have bound : s₁-s₀ ≤ D.coeff*p := by omega
    have gg : s₁ = s₀+(s₁-s₀) := by omega
    have d : mu s₁ ≤ mu s₀ + 4*(s₁-s₀) := by
      have aux := muDiff s₀ (s₁-s₀)
      rw [←gg] at aux
      exact aux
    have v := Nat.add_le_add_left (Nat.mul_le_mul_left 4 bound) (mu s₀)
    change mu s₁ ≤ mu s₀ + (4*D.coeff)*p
    rw [Nat.mul_assoc]
    exact Nat.le_trans d v

theorem actual_recurrence : Recurs NativeEvent := schedule13.recurs

/-- Literal one-line external statement of the blank machine's recurrence. -/
theorem beeps_infinitely_often :
    ∀ N : Nat, ∃ t : Nat, N ≤ t ∧ (native.step (native.run t)).2.beep = true := by
  intro N
  obtain ⟨t,ht,ev⟩ := actual_recurrence N
  exact ⟨t,ht,(native.eventSystem_beep t).1 ev⟩

theorem marked_slot_exact (t : Nat) : NativeEvent t ↔
    (native.run t).state = some 1 ∧ (native.run t).tape (native.run t).head = 0 := by
  change native.eventSystem.BeepAt t ↔ _
  rw [native.eventSystem_beep]
  let c := native.run t
  change (native.step c).2.beep = true ↔ c.state = some 1 ∧ c.tape c.head = 0
  constructor
  · intro hb
    obtain ⟨q,a,hq,ha,hm⟩ := (native.beeps_iff_defined_mark c).1 hb
    have e : nativeTable q (c.tape c.head) = some a := ha
    have mark : (nativeTable q (c.tape c.head)).any (fun z => z.marked) = true := by
      simp [e,hm]
    obtain ⟨x,y⟩ := (literal_beep_unique q (c.tape c.head)).1 mark
    exact ⟨by simpa [x] using hq,y⟩
  · rintro ⟨hq,hb⟩
    simp [Machine.step,native,hq,hb,literal_beep_arm,Tick.beep]

theorem marked_pretransitions_infinitely_often :
    ∀ N : Nat, ∃ t : Nat, N ≤ t ∧ (native.run t).state = some 1 ∧
      (native.run t).tape (native.run t).head = 0 := by
  intro N
  obtain ⟨t,late,b⟩ := actual_recurrence N
  exact ⟨t,late,(marked_slot_exact t).1 b⟩

private theorem stopGivesInactive (c : NativeConfig)
    (bad : (native.step c).2.stop ≠ none) : (native.step c).1.state = none := by
  cases hs : c.state with
  | none => simp [Machine.step,hs,Tick.stop] at bad
  | some q =>
    cases e : native.transition q (c.tape c.head) with
    | none => simp [Machine.step,hs,e]
    | some a =>
      cases next : a.next with
      | none => simp [Machine.step,hs,e,next]
      | some r => simp [Machine.step,hs,e,next,Tick.stop] at bad

theorem never_stops (t : Nat) : (native.step (native.run t)).2.stop = none := by
  by_cases eq : (native.step (native.run t)).2.stop = none
  · exact eq
  · have start : (native.run (t+1)).state = none := by
      change (native.advance (t+1) native.initial).state = none
      rw [native.advance_succ_end]; exact stopGivesInactive _ eq
    have later (n : Nat) : (native.run (t+1+n)).state = none := by
      induction n with
      | zero => exact start
      | succ n ih =>
        change (native.advance (t+1+n+1) native.initial).state = none
        rw [native.advance_succ_end]
        simp [Machine.step,show (native.advance (t+1+n) native.initial).state = none from ih]
    have g := muGe (t+1)
    have time : mu (t+1) = t+1+(mu (t+1)-(t+1)) := by omega
    have dead : (native.run (mu (t+1))).state = none := by
      rw [time]; exact later _
    rw [nativeAt] at dead
    simp [encode] at dead

def arithmeticEvent13 : EventFormula NativeEvent :=
  (LineFormula.eventFormula native rfl).transport (fun t => (native.eventSystem_beep t).symm)

/-- First-order PA formula generated from the exact ternary table,
not the six-ink source formula or an external clock surrogate. -/
abbrev recurrenceSentence13 : Form := arithmeticEvent13.recurrence

theorem recurrence_closed : recurrenceSentence13.freeVars = [] :=
  arithmeticEvent13.recurrence_closed

theorem recurrence_sentence_exact (env : Env) :
    recurrenceSentence13.holds env ↔ Recurs NativeEvent :=
  arithmeticEvent13.recurrence_exact env

/-- Independence of recurrence for this literal blank chart.
The PA unprovability proof uses actual transported quiet intervals,
not merely external equivalence to another recurrence proposition. -/
theorem pa_independent : ¬ Derives recurrenceSentence13 ∧
    ¬ Derives (.neg recurrenceSentence13) :=
  cost13.independent_of_costed arithmeticEvent13

#print axioms Stair13.beeps_infinitely_often
#print axioms Stair13.pa_independent
#print axioms Stair13.recurrence_sentence_exact
#print axioms Stair13.never_stops

end Stair13

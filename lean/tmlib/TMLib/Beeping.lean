import Shared

/-!
# `TMLib.Beeping`

Re-exports `Shared.Beeping` and `Shared.Beeping.Machines` and supplies
cumulative beep counting (`beepCount`), unbounded-count characterization
(`BeepsInfinitelyManyTimes`), and complete equivalences between:
- `BeepsInfinitelyOften` (`∀ N, ∃ t ≥ N, M.BeepAt t`)
- `BeepsInfinitelyManyTimes` (`∀ n, ∃ t, n < beepCount M t`)
- `¬ M.EventuallySilent`
- `¬ M.FiniteEventTimes`

For physical machines (`Shared.Beeping.Machines.Machine`), proves exact
asymptotic equivalence between state-entry (`M.entering B`), state-exit
(`M.exiting B`), infinite state-visit sets, and the union of the two
single-marked transitions (`M.singleMarked B false` and `M.singleMarked B true`).
-/

namespace Shared.Beeping.EventSystem

variable {C : Type} (M : EventSystem C)

/-- Standard cofinal beeping predicate: after every time `N`, another beep occurs. -/
def BeepsInfinitelyOften : Prop :=
  ∀ N, ∃ t ≥ N, M.BeepAt t

/-- Cumulative number of transitions in `[0, t)` that emitted a beep. -/
def beepCount : Nat → Nat
  | 0 => 0
  | t + 1 => beepCount t + if (M.step (M.run t)).2 then 1 else 0

/-- Unbounded cumulative beep count: for every threshold `n`, `beepCount` exceeds `n`. -/
def BeepsInfinitelyManyTimes : Prop :=
  ∀ n, ∃ t, n < M.beepCount t

@[simp] theorem beepCount_zero : M.beepCount 0 = 0 := rfl

@[simp] theorem beepCount_succ (t : Nat) :
    M.beepCount (t + 1) = M.beepCount t + if (M.step (M.run t)).2 then 1 else 0 := rfl

theorem beepCount_succ_of_beep {t : Nat} (h : M.BeepAt t) :
    M.beepCount (t + 1) = M.beepCount t + 1 := by
  have hb : (M.step (M.run t)).2 = true := h
  simp [beepCount, hb]

theorem beepCount_succ_of_not_beep {t : Nat} (h : ¬ M.BeepAt t) :
    M.beepCount (t + 1) = M.beepCount t := by
  have hb : ¬ ((M.step (M.run t)).2 = true) := h
  simp [beepCount, hb]

theorem beepCount_mono {t₁ t₂ : Nat} (h : t₁ ≤ t₂) :
    M.beepCount t₁ ≤ M.beepCount t₂ := by
  induction h with
  | refl => exact Nat.le_refl _
  | @step k _ ih =>
    simp only [beepCount_succ]
    omega

theorem beepCount_le (t : Nat) : M.beepCount t ≤ t := by
  induction t with
  | zero => simp
  | succ t ih =>
    simp only [beepCount_succ]
    split <;> omega

theorem beepCount_stabilizes {T : Nat} (hT : ∀ t, T ≤ t → ¬ M.BeepAt t) :
    ∀ t, T ≤ t → M.beepCount t = M.beepCount T := by
  intro t ht
  induction ht with
  | refl => rfl
  | @step k hk ih =>
    rw [M.beepCount_succ_of_not_beep (hT k hk), ih]

theorem beepCount_bounded_of_eventuallySilent (h : M.EventuallySilent) :
    ∃ B, ∀ t, M.beepCount t ≤ B := by
  obtain ⟨T, hT⟩ := h
  refine ⟨M.beepCount T, ?_⟩
  intro t
  by_cases hle : t ≤ T
  · exact M.beepCount_mono hle
  · have hge : T ≤ t := by omega
    rw [M.beepCount_stabilizes hT t hge]
    exact Nat.le_refl _

@[simp] theorem beepsInfinitelyOften_iff_infinitelyManyBeeps :
    M.BeepsInfinitelyOften ↔ M.InfinitelyManyBeeps := Iff.rfl

theorem beepsInfinitelyOften_iff_not_eventuallySilent :
    M.BeepsInfinitelyOften ↔ ¬ M.EventuallySilent :=
  (M.not_eventuallySilent_iff_infinitelyMany).symm

theorem beepsInfinitelyOften_iff_not_finiteEventTimes :
    M.BeepsInfinitelyOften ↔ ¬ M.FiniteEventTimes := by
  rw [M.beepsInfinitelyOften_iff_not_eventuallySilent, M.eventuallySilent_iff_finiteEventTimes]

theorem beepsInfinitelyOften_iff_beepsInfinitelyManyTimes :
    M.BeepsInfinitelyOften ↔ M.BeepsInfinitelyManyTimes := by
  constructor
  · intro h n
    induction n with
    | zero =>
      obtain ⟨t, _, hb⟩ := h 0
      refine ⟨t + 1, ?_⟩
      rw [M.beepCount_succ_of_beep hb]
      omega
    | succ n ih =>
      obtain ⟨t₀, ht₀⟩ := ih
      obtain ⟨t, hge, hb⟩ := h t₀
      have hmono := M.beepCount_mono hge
      refine ⟨t + 1, ?_⟩
      rw [M.beepCount_succ_of_beep hb]
      omega
  · intro h
    rw [M.beepsInfinitelyOften_iff_not_eventuallySilent]
    intro hs
    obtain ⟨B, hB⟩ := M.beepCount_bounded_of_eventuallySilent hs
    obtain ⟨t, ht⟩ := h B
    have hle := hB t
    omega

theorem beepsInfinitelyManyTimes_iff_not_eventuallySilent :
    M.BeepsInfinitelyManyTimes ↔ ¬ M.EventuallySilent := by
  rw [← M.beepsInfinitelyOften_iff_beepsInfinitelyManyTimes,
      M.beepsInfinitelyOften_iff_not_eventuallySilent]

theorem beepsInfinitelyManyTimes_iff_not_finiteEventTimes :
    M.BeepsInfinitelyManyTimes ↔ ¬ M.FiniteEventTimes := by
  rw [← M.beepsInfinitelyOften_iff_beepsInfinitelyManyTimes,
      M.beepsInfinitelyOften_iff_not_finiteEventTimes]

theorem eventuallySilent_iff_bounded_beepCount :
    M.EventuallySilent ↔ ∃ B, ∀ t, M.beepCount t ≤ B := by
  constructor
  · exact M.beepCount_bounded_of_eventuallySilent
  · rintro ⟨B, hB⟩
    apply Classical.byContradiction
    intro hns
    have hinf : M.BeepsInfinitelyManyTimes :=
      (M.beepsInfinitelyManyTimes_iff_not_eventuallySilent).2 hns
    obtain ⟨t, ht⟩ := hinf B
    have hle := hB t
    omega

end Shared.Beeping.EventSystem

namespace Shared.Beeping.EventRefinement

variable {S T : Type} {source : EventSystem S} {target : EventSystem T}

theorem beepsInfinitelyOften_iff (r : EventRefinement source target) :
    source.BeepsInfinitelyOften ↔ target.BeepsInfinitelyOften :=
  r.infinitelyManyBeeps_iff

theorem beepsInfinitelyManyTimes_iff (r : EventRefinement source target) :
    source.BeepsInfinitelyManyTimes ↔ target.BeepsInfinitelyManyTimes := by
  rw [← EventSystem.beepsInfinitelyOften_iff_beepsInfinitelyManyTimes,
      ← EventSystem.beepsInfinitelyOften_iff_beepsInfinitelyManyTimes,
      r.beepsInfinitelyOften_iff]

end Shared.Beeping.EventRefinement

namespace Shared.Beeping.Machines.Machine

variable {n : Nat} (M : Machine n)

/-- Transition `t` enters state `B` iff transition `t + 1` exits state `B`. -/
theorem entering_beepAt_iff_exiting_succ (B : Fin n) (t : Nat) :
    (M.entering B).system.BeepAt t ↔ (M.exiting B).system.BeepAt (t + 1) := by
  rw [Machine.entering_beep_iff, Machine.exiting_beep_iff]

/-- State-entry and state-exit observers have identical eventual-silence behavior:
they differ only on whether initial occupancy at `t = 0` is counted. -/
theorem entering_eventuallySilent_iff_exiting (B : Fin n) :
    (M.entering B).system.EventuallySilent ↔ (M.exiting B).system.EventuallySilent := by
  rw [(M.exiting B).system.eventuallySilent_iff_shift 1]
  unfold EventSystem.EventuallySilent
  constructor
  · rintro ⟨T, hT⟩
    refine ⟨T, fun t ht => ?_⟩
    have heq : 1 + t = t + 1 := by omega
    rw [heq, ← M.entering_beepAt_iff_exiting_succ B t]
    exact hT t ht
  · rintro ⟨T, hT⟩
    refine ⟨T, fun t ht => ?_⟩
    rw [M.entering_beepAt_iff_exiting_succ B t]
    have heq : t + 1 = 1 + t := by omega
    rw [heq]
    exact hT t ht

theorem entering_finiteEventTimes_iff_exiting (B : Fin n) :
    (M.entering B).system.FiniteEventTimes ↔ (M.exiting B).system.FiniteEventTimes := by
  rw [← EventSystem.eventuallySilent_iff_finiteEventTimes,
      ← EventSystem.eventuallySilent_iff_finiteEventTimes,
      M.entering_eventuallySilent_iff_exiting]

theorem entering_beepsInfinitelyOften_iff_exiting (B : Fin n) :
    (M.entering B).system.BeepsInfinitelyOften ↔ (M.exiting B).system.BeepsInfinitelyOften := by
  rw [EventSystem.beepsInfinitelyOften_iff_not_eventuallySilent,
      EventSystem.beepsInfinitelyOften_iff_not_eventuallySilent,
      M.entering_eventuallySilent_iff_exiting]

theorem entering_beepsInfinitelyManyTimes_iff_exiting (B : Fin n) :
    (M.entering B).system.BeepsInfinitelyManyTimes ↔
      (M.exiting B).system.BeepsInfinitelyManyTimes := by
  rw [← EventSystem.beepsInfinitelyOften_iff_beepsInfinitelyManyTimes,
      ← EventSystem.beepsInfinitelyOften_iff_beepsInfinitelyManyTimes,
      M.entering_beepsInfinitelyOften_iff_exiting]

theorem exiting_finiteEventTimes_iff_finiteStateVisits (B : Fin n) :
    (M.exiting B).system.FiniteEventTimes ↔
      (∃ times : List Nat, ∀ t, (M.system.run t).state = B → t ∈ times) := by
  unfold EventSystem.FiniteEventTimes
  simp only [Machine.exiting_beep_iff]

theorem exiting_beepsInfinitelyOften_iff_infiniteStateVisits (B : Fin n) :
    (M.exiting B).system.BeepsInfinitelyOften ↔
      ¬ (∃ times : List Nat, ∀ t, (M.system.run t).state = B → t ∈ times) := by
  rw [EventSystem.beepsInfinitelyOften_iff_not_finiteEventTimes,
      M.exiting_finiteEventTimes_iff_finiteStateVisits]

theorem entering_beepsInfinitelyOften_iff_infiniteStateVisits (B : Fin n) :
    (M.entering B).system.BeepsInfinitelyOften ↔
      ¬ (∃ times : List Nat, ∀ t, (M.system.run t).state = B → t ∈ times) := by
  rw [M.entering_beepsInfinitelyOften_iff_exiting,
      M.exiting_beepsInfinitelyOften_iff_infiniteStateVisits]

theorem enteringStates_beepAt_iff_exitingStates_succ (states : Vector Bool n) (t : Nat) :
    (M.enteringStates states).system.BeepAt t ↔
      (M.exitingStates states).system.BeepAt (t + 1) := by
  rw [Machine.enteringStates_beep_iff, Machine.exitingStates_beep_iff]

/-- Multi-state entry and multi-state exit masks also agree on eventual silence. -/
theorem enteringStates_eventuallySilent_iff_exitingStates (states : Vector Bool n) :
    (M.enteringStates states).system.EventuallySilent ↔
      (M.exitingStates states).system.EventuallySilent := by
  rw [(M.exitingStates states).system.eventuallySilent_iff_shift 1]
  unfold EventSystem.EventuallySilent
  constructor
  · rintro ⟨T, hT⟩
    refine ⟨T, fun t ht => ?_⟩
    have heq : 1 + t = t + 1 := by omega
    rw [heq, ← M.enteringStates_beepAt_iff_exitingStates_succ states t]
    exact hT t ht
  · rintro ⟨T, hT⟩
    refine ⟨T, fun t ht => ?_⟩
    rw [M.enteringStates_beepAt_iff_exitingStates_succ states t]
    have heq : t + 1 = 1 + t := by omega
    rw [heq]
    exact hT t ht

theorem enteringStates_beepsInfinitelyOften_iff_exitingStates (states : Vector Bool n) :
    (M.enteringStates states).system.BeepsInfinitelyOften ↔
      (M.exitingStates states).system.BeepsInfinitelyOften := by
  rw [EventSystem.beepsInfinitelyOften_iff_not_eventuallySilent,
      EventSystem.beepsInfinitelyOften_iff_not_eventuallySilent,
      M.enteringStates_eventuallySilent_iff_exitingStates]

/-- Exiting state `B` decomposes pointwise into the `false`-read and `true`-read
single-marked transitions out of `B`. -/
theorem exiting_beep_iff_singleMarked_or (B : Fin n) (t : Nat) :
    (M.exiting B).system.BeepAt t ↔
      (M.singleMarked B false).system.BeepAt t ∨
        (M.singleMarked B true).system.BeepAt t := by
  rw [Machine.exiting_beep_iff, Machine.singleMarked_beep_iff, Machine.singleMarked_beep_iff]
  constructor
  · intro h
    cases htape : (M.system.run t).tape (M.system.run t).head
    · exact Or.inl ⟨h, rfl⟩
    · exact Or.inr ⟨h, rfl⟩
  · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h

/-- Finite pigeonhole principle for state exit: state `B` is exited infinitely often
iff at least one of its two outgoing rows `(B, false)` or `(B, true)` is taken
infinitely often. -/
theorem exiting_eventuallySilent_iff_singleMarked_and (B : Fin n) :
    (M.exiting B).system.EventuallySilent ↔
      (M.singleMarked B false).system.EventuallySilent ∧
        (M.singleMarked B true).system.EventuallySilent := by
  constructor
  · rintro ⟨T, hT⟩
    refine ⟨⟨T, fun t ht hb => hT t ht ((M.exiting_beep_iff_singleMarked_or B t).2 (Or.inl hb))⟩,
            ⟨T, fun t ht hb => hT t ht ((M.exiting_beep_iff_singleMarked_or B t).2 (Or.inr hb))⟩⟩
  · rintro ⟨⟨T₀, hT₀⟩, ⟨T₁, hT₁⟩⟩
    refine ⟨Nat.max T₀ T₁, fun t ht hb => ?_⟩
    rcases (M.exiting_beep_iff_singleMarked_or B t).1 hb with hb₀ | hb₁
    · exact hT₀ t (Nat.le_trans (Nat.le_max_left _ _) ht) hb₀
    · exact hT₁ t (Nat.le_trans (Nat.le_max_right _ _) ht) hb₁

theorem exiting_beepsInfinitelyOften_iff_singleMarked_or (B : Fin n) :
    (M.exiting B).system.BeepsInfinitelyOften ↔
      (M.singleMarked B false).system.BeepsInfinitelyOften ∨
        (M.singleMarked B true).system.BeepsInfinitelyOften := by
  rw [EventSystem.beepsInfinitelyOften_iff_not_eventuallySilent,
      EventSystem.beepsInfinitelyOften_iff_not_eventuallySilent,
      EventSystem.beepsInfinitelyOften_iff_not_eventuallySilent,
      M.exiting_eventuallySilent_iff_singleMarked_and]
  constructor
  · intro h
    by_cases h₀ : (M.singleMarked B false).system.EventuallySilent
    · exact Or.inr (fun h₁ => h ⟨h₀, h₁⟩)
    · exact Or.inl h₀
  · rintro (h₀ | h₁) ⟨hs₀, hs₁⟩
    · exact h₀ hs₀
    · exact h₁ hs₁

end Shared.Beeping.Machines.Machine

namespace TMLib.Beeping

export Shared.Beeping (EventSystem EventRefinement SegmentSimulation)
export Shared.Beeping.Machines (Move Row Table Machine Config Flags)

export Shared.Beeping.EventSystem
  (BeepAt EventuallySilent FiniteEventTimes HasBeep AtMostOneBeep HasEvent UniqueEvents
   InfinitelyManyBeeps BeepsInfinitelyOften beepCount BeepsInfinitelyManyTimes
   eventuallySilent_iff_finiteEventTimes eventuallySilent_iff_shift
   beepsInfinitelyOften_iff_not_eventuallySilent
   beepsInfinitelyOften_iff_not_finiteEventTimes
   beepsInfinitelyOften_iff_beepsInfinitelyManyTimes
   beepsInfinitelyManyTimes_iff_not_eventuallySilent
   beepsInfinitelyManyTimes_iff_not_finiteEventTimes
   eventuallySilent_iff_bounded_beepCount)

export Shared.Beeping.Machines.Machine
  (entering_beepAt_iff_exiting_succ
   entering_eventuallySilent_iff_exiting
   entering_finiteEventTimes_iff_exiting
   entering_beepsInfinitelyOften_iff_exiting
   entering_beepsInfinitelyManyTimes_iff_exiting
   exiting_finiteEventTimes_iff_finiteStateVisits
   exiting_beepsInfinitelyOften_iff_infiniteStateVisits
   entering_beepsInfinitelyOften_iff_infiniteStateVisits
   enteringStates_eventuallySilent_iff_exitingStates
   enteringStates_beepsInfinitelyOften_iff_exitingStates
   exiting_beep_iff_singleMarked_or
   exiting_eventuallySilent_iff_singleMarked_and
   exiting_beepsInfinitelyOften_iff_singleMarked_or)

end TMLib.Beeping

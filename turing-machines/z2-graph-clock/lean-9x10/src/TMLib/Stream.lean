import TMLib.Beeping

/-!
# `TMLib.Stream`

Transition-labelled multi-symbol emitters (`WordEventSystem`, `machineWordSystem`,
`emittedPrefix`) unifying ordered stream semantics for ω-automata / PA-soundness
monitors (`M236`, `pa-soundness-236`) and PA-fair bitstream emitters (`pa-fair-inplace-852`).

Provides:
- `WordEventSystem Config α` with `run` and `emittedPrefix : Nat → List α` (aliased as
  `prefixWord` for `PASoundness` compatibility).
- Deterministic stream indexing (`OutputPrefix`, `EmitsAtPosition`, `CompleteOutput`,
  `emitsAtPosition_unique`), single-symbol physicality (`AtMostOnePerStep`, `PhysicalBits`),
  and exact bridges to scalar `Shared.Beeping.EventSystem` (`ofEventSystem`, `toEventSystem`).
- `TransitionLabels α n`, `BitLabels n`, and `machineWordSystem` attaching `Option α`
  per `(state, read)` row of a `Shared.Beeping.Machines.Machine n` without altering its run.
- Stuttering-invariant ordered-output refinement (`SameOutput`, `WordRefinement`,
  `WordSegmentSimulation`, `ImplementationCertificate`).
-/

namespace TMLib.Stream

open Shared.Beeping Shared.Beeping.Machines

/-- Deterministic transition system emitting a finite word `List α` on each step. -/
structure WordEventSystem (Config α : Type) where
  initial : Config
  step : Config → Config × List α

namespace WordEventSystem

variable {C α : Type} (M : WordEventSystem C α)

/-- Advance `n` transitions starting from an arbitrary configuration `c`. -/
def advance (c : C) : Nat → C
  | 0 => c
  | n + 1 => (M.step (advance c n)).1

/-- Concatenated output emitted over `n` transitions starting from configuration `c`. -/
def wordFrom (c : C) : Nat → List α
  | 0 => []
  | n + 1 => wordFrom c n ++ (M.step (M.advance c n)).2

/-- Configuration after `t` transitions from `initial`. -/
def run (t : Nat) : C := M.advance M.initial t

/-- Finite prefix `List α` emitted during the first `t` transitions `[0, t)`. -/
def emittedPrefix (t : Nat) : List α := M.wordFrom M.initial t

/-- Compatibility alias matching `PASoundness.WordEventSystem.prefixWord`. -/
abbrev prefixWord (t : Nat) : List α := M.emittedPrefix t

@[simp] theorem run_zero : M.run 0 = M.initial := rfl
@[simp] theorem run_succ (t : Nat) : M.run (t + 1) = (M.step (M.run t)).1 := rfl
@[simp] theorem emittedPrefix_zero : M.emittedPrefix 0 = [] := rfl
@[simp] theorem emittedPrefix_succ (t : Nat) :
    M.emittedPrefix (t + 1) = M.emittedPrefix t ++ (M.step (M.run t)).2 := rfl

theorem advance_add (c : C) (m n : Nat) :
    M.advance c (m + n) = M.advance (M.advance c m) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change (M.step (M.advance c (m + n))).1 =
      (M.step (M.advance (M.advance c m) n)).1
    rw [ih]

theorem wordFrom_add (c : C) (m n : Nat) :
    M.wordFrom c (m + n) = M.wordFrom c m ++ M.wordFrom (M.advance c m) n := by
  induction n with
  | zero => simp [wordFrom]
  | succ n ih =>
    change M.wordFrom c (m + n) ++ (M.step (M.advance c (m + n))).2 =
      M.wordFrom c m ++ (M.wordFrom (M.advance c m) n ++
        (M.step (M.advance (M.advance c m) n)).2)
    rw [ih, M.advance_add, List.append_assoc]

theorem run_add (m n : Nat) :
    M.run (m + n) = M.advance (M.run m) n :=
  M.advance_add M.initial m n

theorem emittedPrefix_add (m n : Nat) :
    M.emittedPrefix (m + n) = M.emittedPrefix m ++ M.wordFrom (M.run m) n :=
  M.wordFrom_add M.initial m n

theorem emittedPrefix_extends {m n : Nat} (h : m ≤ n) :
    ∃ suffix, M.emittedPrefix n = M.emittedPrefix m ++ suffix := by
  refine ⟨M.wordFrom (M.run m) (n - m), ?_⟩
  have heq : m + (n - m) = n := by omega
  rw [← heq, M.emittedPrefix_add]
  simp [heq]

theorem emittedPrefix_length_mono {m n : Nat} (h : m ≤ n) :
    (M.emittedPrefix m).length ≤ (M.emittedPrefix n).length := by
  obtain ⟨suffix, hs⟩ := M.emittedPrefix_extends h
  rw [hs, List.length_append]
  omega

/-- `w` occurs as a finite prefix of the emitted stream at some finite step. -/
def OutputPrefix (w : List α) : Prop :=
  ∃ t suffix, M.emittedPrefix t = w ++ suffix

/-- Symbol `a` is emitted at 0-based stream index `k`. -/
def EmitsAtPosition (k : Nat) (a : α) : Prop :=
  ∃ pre : List α, pre.length = k ∧ M.OutputPrefix (pre ++ [a])

/-- The system emits an infinite stream (every finite position `k` is eventually produced). -/
def CompleteOutput : Prop :=
  ∀ k, ∃ a, M.EmitsAtPosition k a

/-- Physical single-symbol guard: each transition emits at most one symbol (`Option α`). -/
def AtMostOnePerStep : Prop :=
  ∀ t, ((M.step (M.run t)).2).length ≤ 1

/-- Compatibility alias for binary physicality (`PASoundness.WordEventSystem.PhysicalBits`). -/
abbrev PhysicalBits (B : WordEventSystem C Bool) : Prop :=
  B.AtMostOnePerStep

private theorem append_cons_inj :
    ∀ (pre₁ pre₂ : List α) (a₁ a₂ : α) (s₁ s₂ : List α),
      pre₁.length = pre₂.length →
      pre₁ ++ a₁ :: s₁ = pre₂ ++ a₂ :: s₂ →
      a₁ = a₂
  | [], [], _, _, _, _, _, h => (List.cons.inj h).1
  | _ :: _, [], _, _, _, _, hlen, _ => by simp at hlen
  | [], _ :: _, _, _, _, _, hlen, _ => by simp at hlen
  | _ :: xs₁, _ :: xs₂, a₁, a₂, s₁, s₂, hlen, h =>
    append_cons_inj xs₁ xs₂ a₁ a₂ s₁ s₂ (Nat.succ.inj hlen) (List.cons.inj h).2

/-- Determinism of the emitted stream: at most one symbol value can appear at position `k`. -/
theorem emitsAtPosition_unique {k : Nat} {a₁ a₂ : α}
    (h₁ : M.EmitsAtPosition k a₁) (h₂ : M.EmitsAtPosition k a₂) : a₁ = a₂ := by
  rcases h₁ with ⟨pre₁, hlen₁, t₁, suf₁, hp₁⟩
  rcases h₂ with ⟨pre₂, hlen₂, t₂, suf₂, hp₂⟩
  obtain ⟨ext₁, hext₁⟩ := M.emittedPrefix_extends (Nat.le_max_left t₁ t₂)
  obtain ⟨ext₂, hext₂⟩ := M.emittedPrefix_extends (Nat.le_max_right t₁ t₂)
  have hcat : pre₁ ++ a₁ :: (suf₁ ++ ext₁) = pre₂ ++ a₂ :: (suf₂ ++ ext₂) := by
    have lhs : M.emittedPrefix (Nat.max t₁ t₂) = pre₁ ++ a₁ :: (suf₁ ++ ext₁) := by
      rw [hext₁, hp₁]
      simp [List.append_assoc]
    have rhs : M.emittedPrefix (Nat.max t₁ t₂) = pre₂ ++ a₂ :: (suf₂ ++ ext₂) := by
      rw [hext₂, hp₂]
      simp [List.append_assoc]
    exact lhs.symm.trans rhs
  exact append_cons_inj pre₁ pre₂ a₁ a₂ (suf₁ ++ ext₁) (suf₂ ++ ext₂)
    (hlen₁.trans hlen₂.symm) hcat

/-- Map an alphabet homomorphism across emitted words without altering state transitions. -/
def map {β : Type} (f : α → β) : WordEventSystem C β where
  initial := M.initial
  step := fun c => ((M.step c).1, (M.step c).2.map f)

@[simp] theorem map_advance {β : Type} (f : α → β) (c : C) (n : Nat) :
    (M.map f).advance c n = M.advance c n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change (M.step ((M.map f).advance c n)).1 = (M.step (M.advance c n)).1
    rw [ih]

@[simp] theorem map_wordFrom {β : Type} (f : α → β) (c : C) (n : Nat) :
    (M.map f).wordFrom c n = (M.wordFrom c n).map f := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change (M.map f).wordFrom c n ++ ((M.step ((M.map f).advance c n)).2).map f =
      (M.wordFrom c n ++ (M.step (M.advance c n)).2).map f
    rw [ih, M.map_advance, List.map_append]

@[simp] theorem map_run {β : Type} (f : α → β) (t : Nat) :
    (M.map f).run t = M.run t :=
  M.map_advance f M.initial t

@[simp] theorem map_emittedPrefix {β : Type} (f : α → β) (t : Nat) :
    (M.map f).emittedPrefix t = (M.emittedPrefix t).map f :=
  M.map_wordFrom f M.initial t

/-! ### Bridges to Scalar `Shared.Beeping.EventSystem` -/

/-- View a scalar `EventSystem` as a `Unit`-alphabet stream emitter. -/
def ofEventSystem (E : EventSystem C) : WordEventSystem C Unit where
  initial := E.initial
  step := fun c =>
    let s := E.step c
    (s.1, if s.2 then [()] else [])

@[simp] theorem ofEventSystem_run (E : EventSystem C) (t : Nat) :
    (ofEventSystem E).run t = E.run t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [run_succ, EventSystem.run_succ, ← ih]
    rfl

@[simp] theorem ofEventSystem_emittedPrefix_length (E : EventSystem C) (t : Nat) :
    ((ofEventSystem E).emittedPrefix t).length = E.beepCount t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [emittedPrefix_succ, List.length_append, ih, EventSystem.beepCount_succ,
        ofEventSystem_run]
    dsimp [ofEventSystem]
    cases (E.step (E.run t)).2 <;> simp

/-- Collapse emitted non-empty words to scalar activity events. -/
def toEventSystem : EventSystem C where
  initial := M.initial
  step := fun c =>
    let s := M.step c
    (s.1, !(s.2.isEmpty))

@[simp] theorem toEventSystem_run (t : Nat) :
    M.toEventSystem.run t = M.run t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [EventSystem.run_succ, run_succ, ih]
    rfl

theorem emittedPrefix_length_eq_beepCount (hphys : M.AtMostOnePerStep) (t : Nat) :
    (M.emittedPrefix t).length = M.toEventSystem.beepCount t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [emittedPrefix_succ, List.length_append, ih, EventSystem.beepCount_succ,
        toEventSystem_run]
    have hlen := hphys t
    have hstep : (M.toEventSystem.step (M.run t)).2 = !((M.step (M.run t)).2.isEmpty) := rfl
    rw [hstep]
    cases hw : (M.step (M.run t)).2 with
    | nil => simp
    | cons a rest =>
      rw [hw] at hlen
      cases rest with
      | nil => simp
      | cons b _ => simp at hlen

private theorem list_split_at :
    ∀ (xs : List α) (k : Nat), k < xs.length →
      ∃ pre a suf, pre.length = k ∧ xs = pre ++ [a] ++ suf
  | [], _, h => by simp at h
  | a :: xs, 0, _ => ⟨[], a, xs, rfl, rfl⟩
  | b :: xs, k + 1, h => by
    have hk : k < xs.length := by simpa using h
    obtain ⟨pre, a, suf, hlen, heq⟩ := list_split_at xs k hk
    refine ⟨b :: pre, a, suf, by simp [hlen], ?_⟩
    simp [heq]

theorem completeOutput_iff_unbounded_emittedPrefix :
    M.CompleteOutput ↔ ∀ k, ∃ t, k < (M.emittedPrefix t).length := by
  constructor
  · intro hc k
    obtain ⟨a, pre, hlen, t, suf, hp⟩ := hc k
    refine ⟨t, ?_⟩
    rw [hp, List.length_append, List.length_append, hlen]
    simp
    omega
  · intro hunb k
    obtain ⟨t, ht⟩ := hunb k
    obtain ⟨pre, a, suf, hlen, hp⟩ := list_split_at (M.emittedPrefix t) k ht
    exact ⟨a, pre, hlen, t, suf, hp⟩

theorem completeOutput_iff_beepsInfinitelyOften (hphys : M.AtMostOnePerStep) :
    M.CompleteOutput ↔ M.toEventSystem.BeepsInfinitelyOften := by
  rw [M.completeOutput_iff_unbounded_emittedPrefix,
      EventSystem.beepsInfinitelyOften_iff_beepsInfinitelyManyTimes]
  unfold EventSystem.BeepsInfinitelyManyTimes
  simp only [M.emittedPrefix_length_eq_beepCount hphys]

end WordEventSystem

/-! ### Transition-Labelled Turing Machine Stream Emitters -/

/-- Static optional-symbol table: two `Option α` labels (`read = false`, `read = true`)
for each physical state `Fin n`. `none` is a silent transition; `some a` emits `[a]`. -/
abbrev TransitionLabels (α : Type) (n : Nat) := Vector (Option α × Option α) n

/-- Binary specialization (`0`/`1` bitstream labels) used by `M236` and `pa-fair-inplace-852`. -/
abbrev BitLabels (n : Nat) := TransitionLabels Bool n

def TransitionLabels.at {α : Type} {n : Nat} (labels : TransitionLabels α n)
    (q : Fin n) (read : Bool) : Option α :=
  if read then labels[q].2 else labels[q].1

def TransitionLabels.ofFn {α : Type} {n : Nat}
    (f : Fin n → Bool → Option α) : TransitionLabels α n :=
  Vector.ofFn fun q => (f q false, f q true)

@[simp] theorem TransitionLabels.at_ofFn {α : Type} {n : Nat}
    (f : Fin n → Bool → Option α) (q : Fin n) (read : Bool) :
    (TransitionLabels.ofFn f).at q read = f q read := by
  cases read <;> simp [TransitionLabels.ofFn, TransitionLabels.at]

/-- Attach an `Option α` per-transition emitter to a total binary Turing machine `M`. -/
def machineWordSystem {α : Type} {n : Nat} (M : Machine n)
    (labels : TransitionLabels α n) : WordEventSystem (Config n) α where
  initial := M.initial
  step := fun c => ((M.step c).1, (labels.at c.state (c.tape c.head)).toList)

/-- Function-based convenience constructor emitting `Option α` per `(state, read)`. -/
def machineWordSystemFn {α : Type} {n : Nat} (M : Machine n)
    (label : Fin n → Bool → Option α) : WordEventSystem (Config n) α :=
  machineWordSystem M (TransitionLabels.ofFn label)

@[simp] theorem machineWordSystem_run {α : Type} {n : Nat} (M : Machine n)
    (labels : TransitionLabels α n) (t : Nat) :
    (machineWordSystem M labels).run t = M.system.run t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [WordEventSystem.run_succ, EventSystem.run_succ, ih]
    rfl

theorem machineWordSystem_event {α : Type} {n : Nat} (M : Machine n)
    (labels : TransitionLabels α n) (t : Nat) :
    ((machineWordSystem M labels).step ((machineWordSystem M labels).run t)).2 =
      (labels.at (M.system.run t).state
        ((M.system.run t).tape (M.system.run t).head)).toList := by
  rw [machineWordSystem_run]
  rfl

@[simp] theorem machineWordSystem_emittedPrefix_succ {α : Type} {n : Nat} (M : Machine n)
    (labels : TransitionLabels α n) (t : Nat) :
    (machineWordSystem M labels).emittedPrefix (t + 1) =
      (machineWordSystem M labels).emittedPrefix t ++
        (labels.at (M.system.run t).state
          ((M.system.run t).tape (M.system.run t).head)).toList := by
  rw [WordEventSystem.emittedPrefix_succ, machineWordSystem_event]

theorem machineWordSystem_atMostOnePerStep {α : Type} {n : Nat} (M : Machine n)
    (labels : TransitionLabels α n) :
    (machineWordSystem M labels).AtMostOnePerStep := by
  intro t
  rw [machineWordSystem_event]
  cases labels.at (M.system.run t).state ((M.system.run t).tape (M.system.run t).head) <;>
    simp

theorem machineWordSystem_physicalBits {n : Nat} (M : Machine n) (labels : BitLabels n) :
    (machineWordSystem M labels).PhysicalBits :=
  machineWordSystem_atMostOnePerStep M labels

theorem machineWordSystem_finite_support {α : Type} {n : Nat} (M : Machine n)
    (labels : TransitionLabels α n) (t : Nat) :
    ∃ touched : List Int, ∀ pos, pos ∉ touched →
      ((machineWordSystem M labels).run t).tape pos = M.blank := by
  rw [machineWordSystem_run]
  exact M.run_finite_support t

/-! ### Ordered-Output Equivalence and Stuttering Refinement -/

/-- Extensional equality of finite prefixes of emitted symbols (timing-invariant). -/
def SameOutput {S T α : Type} (source : WordEventSystem S α)
    (target : WordEventSystem T α) : Prop :=
  ∀ w, source.OutputPrefix w ↔ target.OutputPrefix w

theorem sameOutput_emitsAtPosition {S T α : Type}
    {source : WordEventSystem S α} {target : WordEventSystem T α}
    (h : SameOutput source target) (k : Nat) (a : α) :
    source.EmitsAtPosition k a ↔ target.EmitsAtPosition k a := by
  unfold WordEventSystem.EmitsAtPosition
  exact ⟨fun ⟨pre, hl, hp⟩ => ⟨pre, hl, (h _).mp hp⟩,
         fun ⟨pre, hl, hp⟩ => ⟨pre, hl, (h _).mpr hp⟩⟩

theorem sameOutput_complete {S T α : Type}
    {source : WordEventSystem S α} {target : WordEventSystem T α}
    (h : SameOutput source target) :
    source.CompleteOutput ↔ target.CompleteOutput := by
  unfold WordEventSystem.CompleteOutput
  simp only [sameOutput_emitsAtPosition h]

/-- Global stuttering refinement preserving the ordered emitted word at boundaries. -/
structure WordRefinement {S T α : Type}
    (source : WordEventSystem S α) (target : WordEventSystem T α) where
  Rel : S → T → Prop
  boundary : Nat → Nat
  progress : ∀ i, boundary i < boundary (i + 1)
  related : ∀ i, Rel (source.run i) (target.run (boundary i))
  prefix_eq : ∀ i, target.emittedPrefix (boundary i) = source.emittedPrefix i

namespace WordRefinement

variable {S T α : Type} {source : WordEventSystem S α} {target : WordEventSystem T α}
variable (r : WordRefinement source target)

theorem startup_silent : target.emittedPrefix (r.boundary 0) = [] := by
  rw [r.prefix_eq, WordEventSystem.emittedPrefix_zero]

theorem boundary_mono {i j : Nat} (h : i ≤ j) : r.boundary i ≤ r.boundary j := by
  induction h with
  | refl => exact Nat.le_refl _
  | @step j _ ih => exact Nat.le_trans ih (Nat.le_of_lt (r.progress j))

theorem boundary_strict {i j : Nat} (h : i < j) : r.boundary i < r.boundary j :=
  Nat.lt_of_lt_of_le (r.progress i) (r.boundary_mono (by omega))

theorem boundary_ge (i : Nat) : r.boundary 0 + i ≤ r.boundary i := by
  induction i with
  | zero => omega
  | succ i ih =>
    have hp := r.progress i
    omega

theorem cofinal (t : Nat) : ∃ i, t < r.boundary i := by
  refine ⟨t + 1, ?_⟩
  have hg := r.boundary_ge (t + 1)
  omega

theorem sameOutput (r : WordRefinement source target) : SameOutput source target := by
  intro w
  constructor
  · rintro ⟨n, suffix, hn⟩
    exact ⟨r.boundary n, suffix, (r.prefix_eq n).trans hn⟩
  · rintro ⟨n, suffix, hn⟩
    obtain ⟨i, hi⟩ := r.cofinal n
    obtain ⟨tail, ht⟩ := target.emittedPrefix_extends (Nat.le_of_lt hi)
    refine ⟨i, suffix ++ tail, ?_⟩
    rw [← r.prefix_eq i, ht, hn, List.append_assoc]

theorem emitsAtPosition_iff (r : WordRefinement source target) (k : Nat) (a : α) :
    source.EmitsAtPosition k a ↔ target.EmitsAtPosition k a :=
  sameOutput_emitsAtPosition r.sameOutput k a

theorem completeOutput_iff (r : WordRefinement source target) :
    source.CompleteOutput ↔ target.CompleteOutput :=
  sameOutput_complete r.sameOutput

def refl (M : WordEventSystem S α) : WordRefinement M M where
  Rel := Eq
  boundary := id
  progress := fun i => Nat.lt_succ_self i
  related := fun _ => rfl
  prefix_eq := fun _ => rfl

def trans {U : Type} {last : WordEventSystem U α}
    (r₂ : WordRefinement target last) : WordRefinement source last where
  Rel := fun s u => ∃ t, r.Rel s t ∧ r₂.Rel t u
  boundary := fun i => r₂.boundary (r.boundary i)
  progress := fun i => r₂.boundary_strict (r.progress i)
  related := fun i => ⟨target.run (r.boundary i), r.related i, r₂.related (r.boundary i)⟩
  prefix_eq := fun i => (r₂.prefix_eq (r.boundary i)).trans (r.prefix_eq i)

def map {β : Type} (f : α → β) : WordRefinement (source.map f) (target.map f) where
  Rel := r.Rel
  boundary := r.boundary
  progress := r.progress
  related := by intro i; simpa using r.related i
  prefix_eq := by intro i; simp only [WordEventSystem.map_emittedPrefix, r.prefix_eq]

end WordRefinement

/-- Local block simulation obligations for `WordEventSystem` compilers. -/
structure WordSegmentSimulation {S T α : Type}
    (source : WordEventSystem S α) (target : WordEventSystem T α) where
  Rel : S → T → Prop
  startup : Nat
  initial : Rel source.initial (target.run startup)
  startup_silent : target.emittedPrefix startup = []
  duration : S → T → Nat
  positive : ∀ s t, Rel s t → 0 < duration s t
  next : ∀ s t, Rel s t →
    Rel (source.step s).1 (target.advance t (duration s t))
  word_eq : ∀ s t, Rel s t →
    target.wordFrom t (duration s t) = (source.step s).2

namespace WordSegmentSimulation

variable {S T α : Type} {source : WordEventSystem S α} {target : WordEventSystem T α}
variable (r : WordSegmentSimulation source target)

def boundary : Nat → Nat
  | 0 => r.startup
  | i + 1 => boundary i + r.duration (source.run i) (target.run (boundary i))

theorem related_boundary (i : Nat) :
    r.Rel (source.run i) (target.run (r.boundary i)) := by
  induction i with
  | zero => simpa [boundary] using r.initial
  | succ i ih =>
    have hn := r.next _ _ ih
    change r.Rel (source.step (source.run i)).1
      (target.run (r.boundary i + r.duration (source.run i) (target.run (r.boundary i))))
    rw [WordEventSystem.run_add]
    exact hn

theorem boundary_progress (i : Nat) : r.boundary i < r.boundary (i + 1) := by
  have hp := r.positive _ _ (r.related_boundary i)
  change r.boundary i < r.boundary i + r.duration (source.run i) (target.run (r.boundary i))
  omega

theorem prefix_eq (i : Nat) :
    target.emittedPrefix (r.boundary i) = source.emittedPrefix i := by
  induction i with
  | zero => exact r.startup_silent
  | succ i ih =>
    change target.emittedPrefix
      (r.boundary i + r.duration (source.run i) (target.run (r.boundary i))) = _
    rw [WordEventSystem.emittedPrefix_add, ih, r.word_eq _ _ (r.related_boundary i)]
    rfl

def toRefinement : WordRefinement source target where
  Rel := r.Rel
  boundary := r.boundary
  progress := r.boundary_progress
  related := r.related_boundary
  prefix_eq := r.prefix_eq

theorem sameOutput (r : WordSegmentSimulation source target) : SameOutput source target :=
  r.toRefinement.sameOutput

theorem completeOutput_iff (r : WordSegmentSimulation source target) :
    source.CompleteOutput ↔ target.CompleteOutput :=
  r.toRefinement.completeOutput_iff

end WordSegmentSimulation

/-- Reusable conditional implementation certificate for a transition-labelled machine. -/
structure ImplementationCertificate {S α : Type} (source : WordEventSystem S α)
    {n : Nat} (M : Machine n) where
  labels : TransitionLabels α n
  simulation : WordSegmentSimulation source (machineWordSystem M labels)

namespace ImplementationCertificate

variable {S α : Type} {source : WordEventSystem S α} {n : Nat} {M : Machine n}

theorem sameOutput (cert : ImplementationCertificate source M) :
    SameOutput source (machineWordSystem M cert.labels) :=
  cert.simulation.sameOutput

theorem completeOutput_iff (cert : ImplementationCertificate source M) :
    source.CompleteOutput ↔ (machineWordSystem M cert.labels).CompleteOutput :=
  cert.simulation.completeOutput_iff

theorem emitsAtPosition_iff (cert : ImplementationCertificate source M) (k : Nat) (a : α) :
    source.EmitsAtPosition k a ↔ (machineWordSystem M cert.labels).EmitsAtPosition k a :=
  cert.simulation.toRefinement.emitsAtPosition_iff k a

theorem atMostOnePerStep (cert : ImplementationCertificate source M) :
    (machineWordSystem M cert.labels).AtMostOnePerStep :=
  machineWordSystem_atMostOnePerStep M cert.labels

end ImplementationCertificate

end TMLib.Stream

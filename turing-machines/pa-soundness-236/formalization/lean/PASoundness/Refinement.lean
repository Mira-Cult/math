import TMLib.Stream

/-!
Compatibility names for the shared ordered-output semantics and refinements.
The PA-soundness fixtures below use the same transition flags, ordered words
and strictly positive step blocks as before.
-/
namespace PASoundness

export TMLib.Stream (WordEventSystem)

end PASoundness

namespace TMLib.Stream.WordEventSystem

variable {C A : Type} (M : WordEventSystem C A)

@[simp] theorem prefix_zero : M.prefixWord 0 = [] :=
  TMLib.Stream.WordEventSystem.emittedPrefix_zero M

@[simp] theorem prefix_succ (n : Nat) :
    M.prefixWord (n + 1) = M.prefixWord n ++ (M.step (M.run n)).2 :=
  TMLib.Stream.WordEventSystem.emittedPrefix_succ M n

theorem prefix_add (m n : Nat) :
    M.prefixWord (m + n) = M.prefixWord m ++ M.wordFrom (M.run m) n :=
  TMLib.Stream.WordEventSystem.emittedPrefix_add M m n

theorem prefix_extends {m n : Nat} (h : m ≤ n) :
    ∃ suffix, M.prefixWord n = M.prefixWord m ++ suffix :=
  TMLib.Stream.WordEventSystem.emittedPrefix_extends M h

@[simp] theorem map_prefix {B : Type} (f : A → B) (n : Nat) :
    (M.map f).prefixWord n = (M.prefixWord n).map f :=
  TMLib.Stream.WordEventSystem.map_emittedPrefix M f n

end TMLib.Stream.WordEventSystem

namespace PASoundness
namespace WordEventSystem

export TMLib.Stream.WordEventSystem
  (mk initial step advance wordFrom run prefixWord run_zero run_succ advance_add prefix_zero prefix_succ prefix_add prefix_extends map_prefix emitsAtPosition_unique
   wordFrom_add run_add OutputPrefix EmitsAtPosition CompleteOutput PhysicalBits
   map map_advance map_wordFrom map_run)

end WordEventSystem

export TMLib.Stream (SameOutput sameOutput_emitsAtPosition sameOutput_complete)

export TMLib.Stream (WordRefinement WordSegmentSimulation)

namespace WordRefinement
export TMLib.Stream.WordRefinement
  (mk Rel boundary progress related prefix_eq startup_silent boundary_mono
   boundary_strict boundary_ge cofinal sameOutput emitsAtPosition_iff
   completeOutput_iff refl trans map)
end WordRefinement

abbrev SegmentSimulation {S T A : Type}
    (source : WordEventSystem S A) (target : WordEventSystem T A) :=
  TMLib.Stream.WordSegmentSimulation source target

namespace SegmentSimulation
export TMLib.Stream.WordSegmentSimulation
  (mk Rel startup initial startup_silent duration positive next word_eq
   boundary related_boundary boundary_progress prefix_eq toRefinement
   sameOutput completeOutput_iff)
end SegmentSimulation

/-- A universally quantified compiler fixture: two physical transitions per
source transition, one silent then one exact ordered output. -/
def delayTwo {S A : Type} (source : WordEventSystem S A) : WordEventSystem (S × Bool) A where
  initial := (source.initial, false)
  step := fun (s, phase) => if phase then (((source.step s).1, false), (source.step s).2)
    else ((s, true), [])

def delayTwoSimulation {S A : Type} (source : WordEventSystem S A) :
    WordSegmentSimulation source (delayTwo source) where
  Rel := fun s t => t = (s, false)
  startup := 0
  initial := rfl
  startup_silent := rfl
  duration := fun _ _ => 2
  positive := by intros; decide
  next := by
    intro s t ht
    subst t
    simp [WordEventSystem.advance, delayTwo]
  word_eq := by
    intro s t ht
    subst t
    simp [WordEventSystem.wordFrom, WordEventSystem.advance, delayTwo]

theorem delayTwo_preserves_ordered_output {S A : Type} (source : WordEventSystem S A) :
    SameOutput source (delayTwo source) := (delayTwoSimulation source).sameOutput

/-- One silent initialization transition, followed by the exact source. The
startup can be composed with positive-block refinements without discarding
any event. -/
def silentBoot {S A : Type} (source : WordEventSystem S A) : WordEventSystem (Option S) A where
  initial := none
  step := fun c => match c with
    | none => (some source.initial, [])
    | some s => (some (source.step s).1, (source.step s).2)

def silentBootSimulation {S A : Type} (source : WordEventSystem S A) :
    WordSegmentSimulation source (silentBoot source) where
  Rel := fun s t => t = some s
  startup := 1
  initial := rfl
  startup_silent := rfl
  duration := fun _ _ => 1
  positive := by intros; decide
  next := by
    intro s t ht
    subst t
    rfl
  word_eq := by
    intro s t ht
    subst t
    rfl

theorem silentBoot_preserves_ordered_output {S A : Type} (source : WordEventSystem S A) :
    SameOutput source (silentBoot source) := (silentBootSimulation source).sameOutput

/-- Physical legality is not a consequence of word equality. A multi-signal
abstract transition is rejected by the separate guard. -/
def simultaneousBits : WordEventSystem Unit Bool where
  initial := ()
  step := fun _ => ((), [false, true])

theorem simultaneousBits_not_physical : ¬ simultaneousBits.PhysicalBits := by
  intro h
  have hzero := h 0
  change 2 ≤ 1 at hzero
  omega

end PASoundness

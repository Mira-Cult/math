import GradedClocks.ClosedOpening.Numerical.Invariant
import GradedClocks.ClosedOpening.Numerical.Build
import GradedClocks.ClosedOpening.Numerical.Interface
import GradedClocks.ClosedOpening.Numerical.Arrow

/-!
# Recognizing entire physical plays

Search terms · partial transition | word iteration | closed openings |
canonical history code | terminal prefix | no switching constituents

Each component runs on the entire input. A zero transition result means
failure. A consumed last digit leading to a blocked position has a positive
result. We retain the exact final position code before reading its live bit.
-/
set_option autoImplicit false

namespace Aperture.Graded.Port.Numerical
open Aperture.Bridge Aperture.Batch Aperture.KB Aperture.Code

namespace Words

variable {S : Type}

/-- A partial step and the given whole-word execution it implements.
One-step correctness is required only on the invariant. -/
structure Simulation (code : S → Nat) (play : S → Word → Option S)
    (good : S → Prop) (f : PR 2) where
  step : Nat → S → Option S
  nil : ∀ s, play s [] = some s
  cons : ∀ a s w, play s (a::w) = (step a s).bind fun t => play t w
  keep : ∀ {s a t}, good s → step a s = some t → good t
  run : ∀ s a, good s → test f (code s) a =
    ((step a s).map (fun t => code t + 1)).getD 0

variable {code : S → Nat} {exec : S → Word → Option S}
  {good : S → Prop} {f : PR 2}

/-- The existing `advance` freezes at an exhausted word or a failed
step. In the latter case the unconsumed suffix may be nonempty. -/
theorem loop_exact (sim : Simulation code exec good f) (i w : Nat) (h : w ≤ i)
    (s : S) (ok : good s) :
    (decode (loop (unary (advance f)) i (encode w (code s + 1)))).2 =
      ((exec s (unpack w)).map (fun t => code t + 1)).getD 0 := by
  induction i generalizing w s with
  | zero =>
    have : w = 0 := by omega
    simp [this, loop, decoded, unpack, sim.nil]
  | succ i ih =>
    cases w with
    | zero =>
      have e : unary (advance f) (encode 0 (code s + 1)) =
          encode 0 (code s + 1) := by simp [runAdvance]
      rw [frozen e, decoded, unpack, sim.nil]
      rfl
    | succ w =>
      rw [loopStep, runAdvance, unpack]
      simp only [Nat.succ_ne_zero, ite_false, Nat.add_sub_cancel, sim.cons, sim.run s _ ok]
      cases e : sim.step (decode w).1 s with
      | none =>
        have frozenFail : unary (advance f) (encode (decode w).2 0) =
            encode (decode w).2 0 := by simp [runAdvance]
        simp only [Option.map_none, Option.getD_none, frozen frozenFail, decoded]
        rfl
      | some t =>
        exact ih _ (by have := small w; omega) t (sim.keep ok e)

def iteratePR (f : PR 2) (initial : Nat) : PR 1 :=
  two (iterate (advance f)) (.proj 0) (pair (.proj 0) (constant (initial + 1)))

def resultPR (f : PR 2) (initial : Nat) : PR 1 := one second (iteratePR f initial)
def legalPR (f : PR 2) (initial : Nat) : PR 1 := one liveTest (iteratePR f initial)

theorem resultPR_exact (sim : Simulation code exec good f) (s : S) (ok : good s) (w : Nat) :
    unary (resultPR f (code s)) w =
      ((exec s (unpack w)).map (fun t => code t + 1)).getD 0 := by
  unfold unary resultPR iteratePR
  rw [runOne, runSecond, runTwo, runPair, runConstant, runIterate]
  exact loop_exact sim w w (Nat.le_refl _) s ok

theorem legalPR_exact (sim : Simulation code exec good f) (s : S) (ok : good s) (w : Nat) :
    unary (legalPR f (code s)) w = if (exec s (unpack w)).isSome then 1 else 0 := by
  have live (z : Nat) : unary liveTest z = if (decode z).2 = 0 then 0 else 1 :=
    (congrArg (unary liveTest) (encoded z).symm).trans (livePair _ _)
  have eq : unary (legalPR f (code s)) w =
      if unary (resultPR f (code s)) w = 0 then 0 else 1 := by
    unfold unary legalPR resultPR
    rw [runOne, live, runOne, runSecond]
  rw [eq, resultPR_exact sim s ok w]
  cases exec s (unpack w) <;> simp

end Words

def arrowSimulation (d : Nat) :
    Words.Simulation Graded.Code.state (Arrow.play (Arrow.board d)) (fun _ => True) (arrowNextPR d) where
  step := arrowNext d
  nil _ := rfl
  cons := arrowPlay_cons d
  keep _ _ := trivial
  run s a _ := arrowNextPR_exact d s a

def arrowWordPR (d : Nat) : PR 1 := Words.legalPR (arrowNextPR d) (Graded.Code.state start)

theorem arrowWordPR_exact (d w : Nat) :
    unary (arrowWordPR d) w =
      if (Arrow.play (Arrow.board d) start (unpack w)).isSome then 1 else 0 :=
  Words.legalPR_exact (arrowSimulation d) start trivial w

def boardWordPR (f : PR 2) : PR 1 := Words.legalPR f (stateCode start)

/-- No digit can switch from one constituent to the other. At level zero
the generated program contains only the arrow recognizer. -/
def acceptsPR (n d : Nat) (f : PR 2) : PR 1 :=
  if n = 0 then arrowWordPR d else
    chooseZero (arrowWordPR d) (boardWordPR f) (constant 1)

private theorem combine (n d : Nat) (f : PR 2) (w : Nat)
    (board : unary (boardWordPR f) w = if Port.legal n d (unpack w) then 1 else 0) :
    unary (acceptsPR n d f) w = if Port.accepts n d (unpack w) then 1 else 0 := by
  by_cases h : n = 0
  · subst n
    rw [acceptsPR, ite_eq_left rfl, Port.bottom, arrowWordPR_exact]
  · have hn : 0 < n := by omega
    rw [acceptsPR, ite_eq_right h]
    unfold unary
    rw [runChoose, runConstant]
    change (if unary (arrowWordPR d) w = 0 then unary (boardWordPR f) w else 1) = _
    rw [arrowWordPR_exact, board, Port.accepts]
    cases (Arrow.play (Arrow.board d) start (unpack w)).isSome <;> simp [hn]

def boardSimulationAt (n d : Nat) (f : PR 2) {P : Position → Prop}
    (keep : ∀ {s a t}, P s → next n d a s = some t → P t)
    (run : ∀ s a, P s → test f (stateCode s) a = optionStateCode (next n d a s)) :
    Words.Simulation stateCode (Port.play n d) P f where
  step := next n d
  nil _ := rfl
  cons _ _ _ := rfl
  keep := keep
  run s a ok := by
    rw [run s a ok]
    cases next n d a s <;> rfl

variable (n d : Nat) (f : PR 2)
  (h : ∀ s a, Good n d s → test f (stateCode s) a = optionStateCode (next n d a s))

def boardSimulation : Words.Simulation stateCode (Port.play n d) (Good n d) f :=
  boardSimulationAt n d f good_next h

include h

/-- Exact final state, even when the last admitted digit consumed a
refused Build. The initial state may be any state satisfying the invariant. -/
theorem boardResultPR_exact (s : Position) (ok : Good n d s) (w : Nat) :
    unary (Words.resultPR f (stateCode s)) w = optionStateCode (Port.play n d s (unpack w)) := by
  rw [Words.resultPR_exact (boardSimulation n d f h) s ok w]
  cases Port.play n d s (unpack w) <;> rfl

theorem boardWordPR_exact (w : Nat) :
    unary (boardWordPR f) w = if Port.legal n d (unpack w) then 1 else 0 :=
  Words.legalPR_exact (boardSimulation n d f h) start (good_start n d) w

theorem acceptsPR_exact (w : Nat) :
    unary (acceptsPR n d f) w = if Port.accepts n d (unpack w) then 1 else 0 :=
  combine n d f w (boardWordPR_exact n d f h w)

/-- Both constituents consume the bad Build, and neither can continue.
The first digit is unrestricted beyond the width and the last digit
may be any natural number. -/
theorem terminalWord (p a b : Nat) (hp : d < p) (ha : a % 5 = 3 ∨ a % 5 = 4) :
    unary (acceptsPR n d f) (pack [p,a]) = 1 ∧
    unary (acceptsPR n d f) (pack [p,a,b]) = 0 := by
  rw [acceptsPR_exact n d f h, acceptsPR_exact n d f h, unpack_pack, unpack_pack]
  have board : Port.play n d start [p,a,b] = none := by
    change (next n d a (.run .dot [.build (Plan.initial p) [wrap d .dot],.observe])).bind
      (fun t => Port.play n d t [b]) = none
    rw [Port.refuse _ _ _ (overwidthBuild hp n _ _)]
    rfl
  have arrow : Arrow.play (Arrow.board d) start [p,a,b] = none := by
    cases p with
    | zero => omega
    | succ j =>
      change Arrow.play (Arrow.board d)
        (step (Arrow.board d) .dot [.observe] a (.build (j+1) [wrap d .dot])) [b] = none
      rw [Arrow.breach _ _ _ _ _ _ ha]
      rfl
  have accepted : Port.accepts n d [p,a] = true := by
    apply Port.arrowPart
    change (some (step (Arrow.board d) .dot [.observe] a (.build p [wrap d .dot]))).isSome = true
    rfl
  rw [accepted]
  simp [Port.accepts, Port.legal, board, arrow]

end Aperture.Graded.Port.Numerical

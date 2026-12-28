import Lean.Meta.Tactic.Simp.RegisterCommand
import GradedClocks.Internal.AperturePrimitive
import GradedClocks.Internal.ApertureBatch
import GradedClocks.Internal.AperturePointers
import GradedClocks.Internal.AperturePR
import GradedClocks.Internal.ApertureBridge
import GradedClocks.Internal.ApertureKBAdapter
import GradedClocks.Internal.ApertureHistoryAdapter
import GradedClocks.Internal.ApertureCompare
import GradedClocks.Internal.ApertureRecognizer
import GradedClocks.Internal.ApertureNumeric
import GradedClocks.Internal.ApertureLinkCode
import GradedClocks.Internal.ApertureGradedRank
import GradedClocks.Internal.ApertureGradedLinkCode
import GradedClocks.Internal.ApertureGradedBoxCode
import GradedClocks.Internal.ApertureGradedStateCode
import GradedClocks.Internal.ApertureGradedFaces
import GradedClocks.Internal.ApertureGradedWireCode
import GradedClocks.Internal.ApertureGradedTransition
import GradedClocks.Internal.ApertureOrder
import GradedClocks.Internal.ApertureGradedRecognizer
import GradedClocks.Internal.ApertureTierBudget

/-! Ordered lift from the raw ask-only tree of an individual program
to a closed cap at any sufficient grade. No inverse on arbitrary graded
states is required. The bounded runner exposes a verification algorithm
for the private expansion of any numerical prefix. -/
namespace Aperture.Graded.Raw
open Aperture.KB

variable {g d K : Nat}

def privateDigit (b : Body g d) (op : Instr g d) :=
  Graded.retained g (instr op) ((control b op).getD 0)

/-- Stop at the last supplied answer. A private step cannot inspect it. -/
inductive Replay (b : Body g d) : Config g d → Word → Word → Prop where
  | done (s : Config g d) : Replay b s [] []
  | ask {x k op a u v} (q : visible op = true)
      (t : Replay b (step (rules b) x k a op) u v) :
      Replay b (.run x (op::k)) (a::u) (a::v)
  | pay {x k op a u v} (h : visible op = false)
      (t : Replay b (step (rules b) x k 0 op) (a::u) v) :
      Replay b (.run x (op::k)) (a::u) (privateDigit b op :: v)

def emit (b : Body g d) : Nat → Config g d → Word → Option Word
  | _, _, [] => some []
  | 0, _, _::_ => none
  | _+1, .blocked, _::_ | _+1, .run _ [], _::_ => none
  | fuel+1, .run x (op::k), a::w =>
    if visible op then
      (emit b fuel (step (rules b) x k a op) w).map (a :: ·)
    else
      (emit b fuel (step (rules b) x k 0 op) (a::w)).map (privateDigit b op :: ·)

namespace Replay
variable {b : Body g d} {s : Config g d} {w v u z : Word}

theorem paid (h : Replay b s w v) (n : Nat) (e : v.length ≤ n) :
    emit b n s w = some v := by
  induction h generalizing n with
  | done => simp [emit]
  | ask q _ ih =>
    cases n with
    | zero => simp at e
    | succ n => simp only [emit,q,ite_true,ih n (by simpa using e),Option.map_some]
  | pay q _ ih =>
    cases n with
    | zero => simp at e
    | succ n => simp only [emit,q,Bool.false_eq_true,ite_false,ih n (by simpa using e),
        Option.map_some]

theorem sound (n : Nat) (h : emit b n s w = some v) : Replay b s w v := by
  induction n generalizing s w v with
  | zero =>
    cases w with
    | nil => simp [emit] at h; subst v; exact .done _
    | cons => simp [emit] at h
  | succ n ih =>
    cases w with
    | nil => simp [emit] at h; subst v; exact .done _
    | cons a w =>
      cases s with
      | blocked => simp [emit] at h
      | run x k =>
        cases k with
        | nil => simp [emit] at h
        | cons op k =>
          rw [emit] at h
          split at h
          · rename_i q
            cases r : emit b n (step (rules b) x k a op) w <;> simp [r] at h
            subst v
            exact .ask q (ih r)
          · rename_i q
            cases r : emit b n (step (rules b) x k 0 op) (a::w) <;> simp [r] at h
            subst v
            exact .pay (by simpa using q) (ih r)

theorem unique (h : Replay b s w v) (e : Replay b s w z) : v = z := by
  have p := h.paid _ (Nat.le_max_left v.length z.length)
  have q := e.paid _ (Nat.le_max_right v.length z.length)
  exact Option.some.inj (p.symm.trans q)

theorem total (hs : Stops (rules b) s)
    (hw : valid (branch visible s (Graded.accessible hs)) w = true) :
    ∃ v, Replay b s w v := by
  induction hs generalizing w with
  | blocked =>
    cases w with
    | nil => exact ⟨_,.done _⟩
    | cons =>
      generalize Graded.accessible (Stops.blocked (R := rules b)) = a at hw
      cases a
      contradiction
  | done x =>
    cases w with
    | nil => exact ⟨_,.done _⟩
    | cons =>
      generalize Graded.accessible (Stops.done (R := rules b) x) = a at hw
      cases a
      contradiction
  | @next x k op all ih =>
    cases w with
    | nil => exact ⟨_,.done _⟩
    | cons a u =>
      rw [unfoldBranch] at hw
      split at hw
      · rename_i q
        obtain ⟨v,p⟩ := ih a (w := u) hw
        exact ⟨_,.ask q p⟩
      · rename_i q
        obtain ⟨v,p⟩ := ih 0 (w := a::u) hw
        exact ⟨_,.pay (by simpa using q) p⟩

theorem legal (le : g ≤ K) (h : Replay b s w v) :
    Code.legal K d (project s) v = true := by
  induction h with
  | done => simp [Code.legal]
  | @ask x k op a u v q t ih =>
    have e : Graded.retained g (instr op) ((control b op).getD a) = a := by
      cases op <;> first | rfl | contradiction
    rw [stepMap,largerStep le,e] at ih
    exact ih
  | pay _ _ ih =>
    rw [stepMap,largerStep le] at ih
    exact ih

/-- Both directions, even when reorderings at private instructions identify digits. -/
theorem ordered (a : Replay b s w v) (c : Replay b s u z) :
    before v z = before w u := by
  induction a generalizing u z with
  | done => cases c <;> rfl
  | @ask x k op i w v q t ih =>
    cases c with
    | done => rfl
    | pay q' => simp [q] at q'
    | @ask _ _ _ j u z _ e =>
      by_cases ij : i = j
      · subst j; simpa [before] using ih e
      · have h : (i == j) = false := beq_eq_false_iff_ne.mpr ij
        simp [before,h]
  | pay q _ ih =>
    cases c with
    | done => rfl
    | ask q' => simp [q] at q'
    | pay _ e => simpa [before] using ih e

private theorem consPrefix {i j : Nat} :
    List.IsPrefix (i::w) (j::u) ↔ i = j ∧ List.IsPrefix w u := by
  simp [List.IsPrefix]

theorem prefixExact (a : Replay b s w v) (c : Replay b s u z) :
    List.IsPrefix v z ↔ List.IsPrefix w u := by
  induction a generalizing u z with
  | done => cases c <;> simp
  | @ask x k op i w v q t ih =>
    cases c with
    | done => simp
    | pay q' => simp [q] at q'
    | @ask _ _ _ j u z _ e =>
      by_cases ij : i = j
      · subst j; simpa [consPrefix] using ih e
      · simp [ij]
  | pay q _ ih =>
    cases c with
    | done => simp
    | ask q' => simp [q] at q'
    | pay _ e => simpa [consPrefix] using ih e

#print axioms paid
#print axioms sound
#print axioms unique
#print axioms total
#print axioms legal
#print axioms ordered
#print axioms prefixExact
end Replay

namespace Control
def tiny : Prog 2 := .feed (.var 0) (.bind (.var 0))
def tinyBody := annotate tiny (d := 2) (by decide)
example : emit tinyBody 32 Graded.start [7] =
    some [2,2,0,0,1,0,0,0,0,0,0,7] := by decide +kernel
example : emit tinyBody 11 Graded.start [7] = none := by decide +kernel
example : emit tinyBody 32 Graded.start [7,11] = none := by decide +kernel
end Control
end Aperture.Graded.Raw

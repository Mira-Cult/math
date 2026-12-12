import ApertureKB

namespace Aperture.KB
open Bridge

-- Finite-word membership does not need a termination proof. We allow
-- redundant labels at deterministic edges exactly as branch does.
def legal (d : Nat) : State Nat Nat → Word → Bool
  | _, [] => true
  | .blocked, _::_ | .run _ [], _::_ => false
  | .run x (op::k), a::w => legal d (step (clock d) x k a op) w

def accept : Nat → Word → Bool
  | 0, w => legal 0 start w
  | _+1, [] => true
  | d+1, a::w => if a = 0 then accept d w else legal (d+1) start w

theorem legalExact (d : Nat) (s : State Nat Nat) (acc : Acc (Edge (clock d)) s) (w : Word) :
    legal d s w = valid (branch (fun _ => true) s acc) w := by
  induction w generalizing s with
  | nil => simp [legal,valid]
  | cons a w ih =>
    cases s with
    | blocked => cases acc; rfl
    | run x k =>
      cases k with
      | nil => cases acc; rfl
      | cons op k =>
        rw [unfoldBranch]
        exact ih _ _

theorem acceptExact (d : Nat) (w : Word) : accept d w = valid (Q true d) w := by
  induction d generalizing w with
  | zero => exact legalExact 0 start (Aperture.accessible (clockStops 0)) w
  | succ d ih =>
    cases w with
    | nil => rfl
    | cons a w =>
      rw [accept,Q,Tree.join,valid]
      split
      · exact ih w
      · exact legalExact _ start (Aperture.accessible (clockStops (d+1))) w

def checker (d y x : Nat) : Nat :=
  let u := unpack y
  let v := unpack x
  let b := if accept d u then accept d v && before u v else accept d v || y < x
  if b then 1 else 0

theorem checkerExact (d y x : Nat) : checker d y x =
    (if (order (Q true d)).lt y x then 1 else 0) := by
  simp only [checker,acceptExact]
  rfl

-- Abstract interface. ApertureCalibration supplies the PR compiler and
-- isolates the remaining checked proof of each closed history sentence.
def Generated (rep : Representation) :=
  ∀ d, ∃ i : Input rep, ∀ y x, test i.code y x = checker d y x

theorem generated {rep} (gen : Generated rep) : ProvesKB rep := by
  intro d
  obtain ⟨i,h⟩ := gen d
  exact ⟨i,fun y x => (h y x).trans (checkerExact d y x)⟩

#print axioms checkerExact
end Aperture.KB

/-!
# Contiguous finite row rosters

Compile a nonempty ordered list of row programs into a nested threshold
dispatcher. Coverage follows from one generic induction; one exact
local row proof per roster entry remains to be supplied.
-/
set_option autoImplicit false
namespace Aperture.PRA.RowRoster
universe u
variable {Code : Type u}

def entries (lo : Nat) : List Code → List (Nat × Code)
  | [] => []
  | p::ps => (lo,p) :: entries (lo+1) ps

/-- The final row is the fallback, exactly as in a contiguous interval
of nested threshold branches. -/
def dispatch (branchAt : Nat → Code → Code → Code)
    (lo : Nat) (first : Code) : List Code → Code
  | [] => first
  | next::rest => branchAt (lo+1) first (dispatch branchAt (lo+1) next rest)

inductive Checked (Row : Nat → Code → Prop) : List (Nat × Code) → Prop where
  | nil : Checked Row []
  | cons {j : Nat} {p : Code} {rest : List (Nat × Code)} :
      Row j p → Checked Row rest → Checked Row ((j,p)::rest)

namespace Checked
variable {Row : Nat → Code → Prop}

theorem head {j : Nat} {p : Code} {rest : List (Nat × Code)}
    (h : Checked Row ((j,p)::rest)) : Row j p := by
  cases h with
  | cons d _ => exact d

theorem tail {j : Nat} {p : Code} {rest : List (Nat × Code)}
    (h : Checked Row ((j,p)::rest)) : Checked Row rest := by
  cases h with
  | cons _ d => exact d
theorem get {rs : List (Nat × Code)}
    (h : Checked Row rs) (r : Nat × Code) (mem : r ∈ rs) : Row r.1 r.2 := by
  induction h with
  | nil => contradiction
  | cons d _ ih =>
    rcases List.mem_cons.mp mem with rfl|mem
    · exact d
    · exact ih mem
end Checked

theorem entriesCount (lo : Nat) (ps : List Code) :
    (entries lo ps).length = ps.length := by
  induction ps generalizing lo with
  | nil => rfl
  | cons p ps ih => simp only [entries,List.length_cons,ih]

/-- This is the exact structural hypothesis of the historical arbitrary
model PRADelayedDispatch.combine. It does not assert the row invariants. -/
def BranchLaw (Row : Nat → Code → Prop) (branchAt : Nat → Code → Code → Code) : Prop :=
  ∀ (i j : Nat) (yes no : Code),
    (j < i → Row j yes) → (i ≤ j → Row j no) → Row j (branchAt i yes no)

/-- One finite ordered roster determines all local row proof obligations,
the literal output program, the threshold indices and the coverage proof.
No manually nested branch proof is supplied. -/
theorem compile (Row : Nat → Code → Prop) (branchAt : Nat → Code → Code → Code)
    (law : BranchLaw Row branchAt) (lo : Nat) (first : Code) (tail : List Code)
    (j : Nat) (low : lo ≤ j) (high : j < lo + tail.length + 1)
    (checked : Checked Row (entries lo (first::tail))) :
    Row j (dispatch branchAt lo first tail) := by
  induction tail generalizing lo first j with
  | nil =>
    have e : j = lo := by simp at high; omega
    subst j
    exact checked.head
  | cons next rest ih =>
    apply law
    · intro h
      have e : j = lo := by omega
      subst j
      exact checked.head
    · intro h
      exact ih (lo+1) next j h (by simp at high; omega) checked.tail

/-- Populate the computed roster and expose its row proofs in order. -/
macro "row_roster " r:term : tactic =>
  `(tactic| (refine $r ?_; repeat' first | apply Checked.cons | exact Checked.nil))

end Aperture.PRA.RowRoster

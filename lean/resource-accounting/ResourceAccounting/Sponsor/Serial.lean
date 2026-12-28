import ResourceAccounting.Sponsor.Calculus

/-!
**Search terms** · serial withdrawal | no discarded sibling |
nonbranching payment | reserve and application only

Stop *before* a pair of jobs. The caller must take responsibility for
both arms. In particular the old selector can never erase a premise in
the middle of a receipt.
-/
set_option autoImplicit false
set_option warningAsError true

namespace StockSponsor.Live

def single : Bill → Option Bill
  | .cap p => some p
  | .apply (.fn p g) x => some (p.fill (x::g))
  | _ => none

inductive Serial : Nat → Bill → Bill → Prop where
  | nil (p : Bill) : Serial 0 p p
  | step {p q u : Bill} {n : Nat} : single p = some q → Serial n q u → Serial (n+1) p u

theorem Serial.one {p q : Bill} (h : single p = some q) : Serial 1 p q :=
  .step h (.nil _)

theorem Serial.spends {n : Nat} {p q : Bill} (e : Serial n p q) : Spends n p q := by
  induction e with
  | nil => exact .nil _
  | @step b _ _ _ h _ ih =>
    refine .step ?_ ih
    cases b <;> try exact h
    case apply f x => cases f <;> exact h
    all_goals contradiction

def collect : Nat → Bill → Option Bill
  | 0,p => some p
  | n+1,p => (single p).bind (collect n)

theorem serial_iff {n : Nat} {p q : Bill} : collect n p = some q ↔ Serial n p q := by
  induction n generalizing p with
  | zero => constructor <;> intro h <;> cases h <;> constructor
  | succ n ih =>
    rw [collect,Option.bind_eq_some_iff]
    constructor
    · rintro ⟨_,e,r⟩
      exact .step e (ih.mp r)
    · intro h
      cases h with
      | step e r => exact ⟨_,e,ih.mpr r⟩

#print axioms Serial.spends
#print axioms serial_iff

end StockSponsor.Live

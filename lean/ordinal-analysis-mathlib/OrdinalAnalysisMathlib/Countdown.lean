import OrdinalAnalysisMathlib.FreeScripts
import OrdinalAnalysisMathlib.ReadingRanks

/-!
# Scheduled prompts and counted local work

Search terms · prompt scheduling | countdown-instruction rank | early exit |
bounded-loop programs | finite startup | private work | exact delay

The charge in §4 of the research edition's ground-script compiler is one
prompt, then a countdown of its digit plus one local update. A schedule
retains all machine data, including any cache. Its erasure must select
the actual script child at that digit or exit to the empty script.
-/
set_option autoImplicit false
namespace Ground.Countdown
open Ordinal OrdinalAnalysis OrdinalAnalysisMathlib.ReadingRanks

structure Schedule (B : Type) where
  shape : B → Free.State
  move : Nat → B → B → Prop
  projects : ∀ {n t s}, move n t s →
    ∃ a k, shape s = a :: k ∧ (shape t = Free.next a k n ∨ shape t = [])
  progress : ∀ s, shape s ≠ [] → ∃ n t, move n t s

namespace Schedule
variable {B : Type} (P : Schedule B)

/-- The incoming digit is recorded because distinct digits can produce the
same residual program while incurring different private work. -/
abbrev Node (B : Type) := B × Nat

def child (t s : Node B) : Prop := P.move t.2 t.1 s.1

def charge (t _ : Node B) : Nat := t.2 + 1

abbrev State (B : Type) := Node B × Nat

abbrev Step : State B → State B → Prop := PrivateWork.Step P.child charge

def launch (s : B) (startup : Nat) : State B := ((s,0),startup)

theorem prompt {t s : B} {n : Nat} (prev : Nat) (h : P.move n t s) :
    P.Step ((t,n),n+1) ((s,prev),0) :=
  PrivateWork.Step.reply (s := (s,prev)) (t := (t,n)) h

theorem forced (s : Node B) (k : Nat) (t : State B) :
    P.Step t (s,k+1) ↔ t = (s,k) := by
  constructor
  · intro h
    cases h
    rfl
  · rintro rfl
    exact .tick s k

/-- Every zero-count move comes from the scheduled semantics. The incoming
receipt distinguishes even two answers installing the same residual state. -/
theorem prompt_iff (s : Node B) (t : State B) :
    P.Step t (s,0) ↔ P.move t.1.2 t.1.1 s.1 ∧ t.2 = t.1.2 + 1 := by
  rcases s with ⟨s,prev⟩
  rcases t with ⟨⟨t,n⟩,k⟩
  constructor
  · intro h
    cases h with
    | reply e => exact ⟨e,rfl⟩
  · rintro ⟨h,hk⟩
    change k = n+1 at hk
    subst k
    exact P.prompt prev h

/-- A forced block of k ticks leads to a prompt or terminal. -/
theorem drain (s : Node B) (k : Nat) :
    Relation.ReflTransGen P.Step (s,0) (s,k) := by
  induction k with
  | zero => exact .refl
  | succ k ih => exact ih.tail (.tick s k)

theorem fill {t s : B} {n : Nat} (prev start : Nat) (h : P.move n t s) :
    Relation.TransGen P.Step ((t,n),0) ((s,prev),start) := by
  have e := Relation.TransGen.tail' (P.drain (t,n) (n+1)) (P.prompt prev h)
  induction start with
  | zero => exact e
  | succ k ih => exact ih.tail (.tick _ _)

theorem terminal_iff (x : State B) :
    (¬ ∃ y, P.Step y x) ↔ P.shape x.1.1 = [] ∧ x.2 = 0 := by
  rcases x with ⟨⟨s,prev⟩,k⟩
  cases k with
  | succ k =>
    exact ⟨fun h => False.elim (h ⟨_,.tick _ _⟩),fun h => by cases h.2⟩
  | zero =>
    constructor
    · intro h
      refine ⟨?_,rfl⟩
      by_contra ne
      obtain ⟨n,t,ht⟩ := P.progress s ne
      exact h ⟨_,P.prompt prev ht⟩
    · rintro ⟨eq,_⟩ ⟨y,hy⟩
      obtain ⟨a,k,he,_⟩ := P.projects ((P.prompt_iff _ y).mp hy).1
      cases eq.symm.trans he

/-- Erase receipts to recover the original prompt relation. -/
def asks (t s : B) : Prop := ∃ n, P.move n t s

theorem drops {t s : B} (h : P.asks t s) :
    Free.rank (P.shape t) < Free.rank (P.shape s) := by
  obtain ⟨n,hn⟩ := h
  obtain ⟨a,k,hs,ht⟩ := P.projects hn
  rw [hs]
  rcases ht with e|e
  · rw [e]
    exact Free.next_lt _ _ _
  · rw [e,Free.rank_nil]
    exact lt_of_le_of_lt zero_le (Free.next_lt a k n)

instance wfAsks : WellFounded P.asks :=
  Subrelation.wf (fun h => P.drops h)
    (InvImage.wf (fun s => Free.rank (P.shape s)) Ordinal.lt_wf)

instance wfChild : WellFounded P.child :=
  Subrelation.wf (fun {t _} h => ⟨t.2,h⟩) (InvImage.wf Prod.fst P.wfAsks)

instance wf : WellFounded P.Step := PrivateWork.wf P.wfChild charge

noncomputable section

def label (x : State B) : Ordinal.{0} :=
  ω * Free.rank (P.shape x.1.1) + (x.2 : Ordinal)

private theorem finite_gap {a b : Ordinal.{0}} (h : a < b) (k : Nat) :
    ω * a + (k : Ordinal) < ω * b := by
  apply lt_of_lt_of_le _ (mul_le_mul_right (Order.succ_le_iff.mpr h) _)
  rw [Order.succ_eq_add_one, mul_add_one]
  exact add_lt_add_right (natCast_lt_omega0 _) _

theorem strict {x y : State B} (h : P.Step y x) :
    P.label y < P.label x := by
  cases h with
  | tick s k =>
    exact add_lt_add_right (Nat.cast_lt.mpr (Nat.lt_succ_self k)) _
  | reply e =>
    exact lt_of_lt_of_le (finite_gap (P.drops ⟨_,e⟩) _) le_self_add

theorem terminalZero {x : State B} (h : ¬ ∃ y, P.Step y x) :
    P.label x = 0 := by
  obtain ⟨a,b⟩ := (P.terminal_iff x).mp h
  simp [label,a,b]

theorem zero_iff (x : State B) : P.label x = 0 ↔ ¬ ∃ y, P.Step y x := by
  refine ⟨?_,P.terminalZero⟩
  rintro hz ⟨y,hy⟩
  exact (not_lt_of_ge zero_le) ((P.strict hy).trans_eq hz)

/-- A uniform bound on *all* countdown states, including finite startup. -/
theorem bounded (x : State B) : P.label x < ω ^ ω := by
  exact (finite_gap (Free.rank_lt (P.shape x.1.1)) x.2).trans_eq
    (by rw [← opow_one_add,one_add_omega0])

theorem depthBound {s : B} {a : Free.Script} (h : P.shape s = [a]) (k : Nat) :
    P.label (launch s k) < ω ^ ((Free.depth a : Ordinal) + 1 + 1) := by
  simpa only [label,launch,h,Free.rank_cons,Free.rank_nil,zero_add] using
    (finite_gap (Free.weight_lt a) k).trans_eq (show
      ω * ω ^ ((Free.depth a : Ordinal) + 1) =
        ω ^ ((Free.depth a : Ordinal) + 1 + 1) by
          rw [← opow_one_add, ← Nat.cast_add_one, ← Nat.cast_one,
            ← Nat.cast_add, ← Nat.cast_add, Nat.add_comm 1])

def promptRank := WellFounded.rank P.asks
def rank := WellFounded.rank P.Step

theorem promptBound (s : B) : P.promptRank s ≤ Free.rank (P.shape s) := by
  induction s using P.wfAsks.induction with
  | h s ih =>
    apply ((rankRecursion P.asks).exact s _).mpr
    intro t ht
    exact Order.succ_le_iff.mpr (lt_of_le_of_lt (ih t ht) (P.drops ht))

/-- Storing the incoming digit changes no prompt rank, since every move
has a receipt at every copy of its source. -/
theorem receiptRank (s : B) (prev : Nat) :
    WellFounded.rank P.child (s,prev) = P.promptRank s := by
  induction s using P.wfAsks.induction generalizing prev with
  | h s ih =>
    apply le_antisymm
    · apply ((rankRecursion P.child).exact _ _).mpr
      rintro ⟨t,n⟩ ht
      have m : P.asks t s := ⟨n,ht⟩
      rw [ih t m n]
      exact Order.succ_le_iff.mpr (WellFounded.rank_lt_of_rel m)
    · apply ((rankRecursion P.asks).exact _ _).mpr
      rintro t ⟨n,ht⟩
      change Order.succ (P.promptRank t) ≤ _
      rw [← ih t ⟨n,ht⟩ n]
      have m : P.child (t,n) (s,prev) := ht
      exact Order.succ_le_iff.mpr (WellFounded.rank_lt_of_rel m)

theorem exactDelay (s : Node B) (k : Nat) :
    P.rank (s,k) = P.rank (s,0) + (k : Ordinal) :=
  privateDelay P.child charge s k

theorem bounds (x : State B) :
    P.promptRank x.1.1 ≤ P.rank x ∧ P.rank x ≤ P.label x := by
  rcases x with ⟨⟨s,prev⟩,k⟩
  have h := privateBounds P.child charge (s,prev)
  change WellFounded.rank P.child (s,prev) ≤ P.rank ((s,prev),0) ∧
    ∀ k : Nat, P.rank ((s,prev),k) ≤ ω * WellFounded.rank P.child (s,prev) + k at h
  rw [P.receiptRank] at h
  constructor
  · rw [P.exactDelay]
    exact le_trans h.1 le_self_add
  · exact le_trans (h.2 k) (add_le_add_left (mul_le_mul_right (P.promptBound s) _) _)

end
end Schedule
end Ground.Countdown

import OperationalController.Physical.Contract

/-! A proof-erased executable trace for a deterministic transition system.
No external fuel or noncomputable choice of termination time is used. -/
set_option autoImplicit false
namespace StockSponsor.Live.Gentzen.Physical
namespace Deterministic
variable {X : Type}
def Rel (step : X → Option X) (y x : X) : Prop := step x = some y

def stateAt (step : X → Option X) (x : X) : Nat → Option X
  | 0 => some x
  | n+1 => (stateAt step x n).bind step

theorem at_shift {step : X → Option X} {x y : X}
    (e : step x = some y) (n : Nat) : stateAt step x (n+1) = stateAt step y n := by
  induction n with
  | zero => exact e
  | succ n ih => rw [stateAt,ih,stateAt]

theorem acc_of_end {step : X → Option X} {x : X} {n : Nat}
    (h : stateAt step x n = none) : Acc (Rel step) x := by
  induction n generalizing x with
  | zero => contradiction
  | succ n ih =>
    apply Acc.intro
    intro y e
    exact ih ((at_shift e n).symm.trans h)

abbrev Accessible (step : X → Option X) := {x : X // Acc (Rel step) x}

theorem accessible_wf (step : X → Option X) :
    WellFounded (InvImage (Rel step) (fun x : Accessible step => x.val)) := by
  constructor
  intro x
  obtain ⟨x,h⟩ := x
  induction h with
  | intro x _ ih =>
    constructor
    intro y e
    exact ih y.val e

local instance (step : X → Option X) : WellFoundedRelation (Accessible step) where
  rel := InvImage (Rel step) (fun x => x.val)
  wf := accessible_wf step

structure Trace (X : Type) where
  log : List (X × X)
  terminal : X

def follow (step : X → Option X) (x : Accessible step) : Trace X :=
  match e : step x.val with
  | none => ⟨[],x.val⟩
  | some y =>
    let t := follow step ⟨y,x.property.inv e⟩
    ⟨(x.val,y)::t.log,t.terminal⟩
termination_by x
decreasing_by exact e

inductive Replay (step : X → Option X) : X → List (X × X) → X → Prop where
  | nil (x : X) : Replay step x [] x
  | cons {x y z : X} {log : List (X × X)} :
    step x = some y → Replay step y log z → Replay step x ((x,y)::log) z

theorem Replay.indexed {step : X → Option X} {x z : X} {log : List (X × X)}
    (h : Replay step x log z) : stateAt step x log.length = some z := by
  induction h with
  | nil => rfl
  | cons e _ ih =>
    rw [List.length_cons,at_shift e]
    exact ih

theorem Replay.member_reached {step : X → Option X} {x z : X} {log : List (X × X)}
    (h : Replay step x log z) {u v : X} (e : (u,v) ∈ log) :
    ∃ n, stateAt step x n = some u ∧ stateAt step x (n+1) = some v := by
  induction h with
  | nil => cases e
  | @cons x y z log h _ ih =>
    rcases List.mem_cons.mp e with e|e
    · cases e; exact ⟨0,rfl,h⟩
    · obtain ⟨n,a,b⟩ := ih e
      exact ⟨n+1,(at_shift h n).trans a,(at_shift h (n+1)).trans b⟩

theorem follow_exact (step : X → Option X) (x : Accessible step) :
    Replay step x.val (follow step x).log (follow step x).terminal ∧
    step (follow step x).terminal = none := by
  induction x using (accessible_wf step).induction with
  | h x ih =>
    rw [follow]
    split
    · rename_i e
      exact ⟨.nil _,e⟩
    · rename_i y e
      have t := ih ⟨y,x.property.inv e⟩ e
      exact ⟨.cons e t.1,t.2⟩

theorem no_later {step : X → Option X} {x : X} {n : Nat}
    (e : stateAt step x n = none) {k : Nat} (h : n ≤ k) :
    stateAt step x k = none := by
  induction h with
  | refl => exact e
  | step _ ih => rw [stateAt,ih]; rfl

theorem ended_unique {step : X → Option X} {x y z : X} {m n : Nat}
    (hm : stateAt step x m = some y) (hy : step y = none)
    (hn : stateAt step x n = some z) (hz : step z = none) :
    m = n ∧ y = z := by
  have hm1 : stateAt step x (m+1) = none := by rw [stateAt,hm]; exact hy
  have hn1 : stateAt step x (n+1) = none := by rw [stateAt,hn]; exact hz
  have mn : m = n := by
    apply Nat.le_antisymm
    · by_cases h : m ≤ n
      · exact h
      · have t := no_later hn1 (show n+1 ≤ m by omega)
        rw [hm] at t
        contradiction
    · by_cases h : n ≤ m
      · exact h
      · have t := no_later hm1 (show m+1 ≤ n by omega)
        rw [hn] at t
        contradiction
  subst n
  exact ⟨rfl,Option.some.inj (hm.symm.trans hn)⟩

theorem follow_length (step : X → Option X) (x : Accessible step)
    {n : Nat} {z : X} (e : stateAt step x.val n = some z) (stop : step z = none) :
    (follow step x).log.length = n ∧ (follow step x).terminal = z := by
  obtain ⟨a,b⟩ := follow_exact step x
  exact ended_unique a.indexed b e stop

#print axioms acc_of_end
#print axioms Replay.member_reached
#print axioms follow_exact
#print axioms follow_length

/-- Smoke test: the extracted function really runs; the termination
    certificate is erased. -/
def countdown (n : Nat) : Option Nat := if n = 0 then none else some (n-1)
theorem countdown_wf : WellFounded (Rel countdown) := by
  apply Subrelation.wf (r := fun a b : Nat => a < b) (fun {a b} e => ?_) Nat.lt_wfRel.wf
  unfold Rel countdown at e
  split at e
  · contradiction
  · have t := Option.some.inj e
    omega

#eval (follow countdown ⟨5,countdown_wf.apply 5⟩).log
end Deterministic
end StockSponsor.Live.Gentzen.Physical

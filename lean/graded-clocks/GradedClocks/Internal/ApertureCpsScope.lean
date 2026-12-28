import GradedClocks.Internal.ApertureSimulation

namespace Aperture.Pure

def Scoped (d : Nat) : S → Prop
  | .var i => i < d
  | .lam b => Scoped (d+1) b
  | .app g a => Scoped d g ∧ Scoped d a
  | .draw => True

def Bound (d : Nat) : T → Prop
  | .var i => i < d
  | .lam b => Bound (d+1) b
  | .app g a => Bound d g ∧ Bound d a
  | .z => True
  | .q k => Bound d k

variable {d e n : Nat} {u : T}

theorem renBound {r : Nat → Nat} (h : Bound d u) (ok : ∀ i, i < d → r i < e) :
    Bound e (ren r u) := by
  induction u generalizing r d e with
  | var i => exact ok i h
  | lam b ih =>
    apply ih h
    intro i hi
    cases i with
    | zero => exact Nat.zero_lt_succ _
    | succ j => exact Nat.succ_lt_succ (ok j (Nat.lt_of_succ_lt_succ hi))
  | app f a ih jh => exact ⟨ih h.1 ok,jh h.2 ok⟩
  | z => trivial
  | q k ih => exact ih h ok

theorem shiftBound (h : Bound d u) : Bound (d+1) (shift u) :=
  renBound h fun _ => Nat.succ_lt_succ

theorem weakBound (h : Bound (d+1) u) : Bound (d+2) (weaken u) := by
  apply renBound h
  intro i hi
  cases i with
  | zero => exact Nat.zero_lt_succ _
  | succ j => exact Nat.succ_lt_succ hi

theorem subBound {σ : Env} (h : Bound d u) (ok : ∀ i, i < d → Bound e (σ i)) :
    Bound e (sub σ u) := by
  induction u generalizing σ d e with
  | var i => exact ok i h
  | lam b ih =>
    apply ih h
    intro i hi
    cases i with
    | zero => exact Nat.zero_lt_succ _
    | succ j => exact shiftBound (ok j (Nat.lt_of_succ_lt_succ hi))
  | app f a ih jh => exact ⟨ih h.1 ok,jh h.2 ok⟩
  | z => trivial
  | q k ih => exact ih h ok

theorem plugBound {b} (h : Bound (d+1) b) (hu : Bound d u) : Bound d (plug b u) := by
  apply subBound h
  intro i hi
  cases i with
  | zero => exact hu
  | succ j => exact Nat.lt_of_succ_lt_succ hi

theorem numBound (h : Bound d u) : Bound d (liftNum u) := by
  have n := shiftBound (shiftBound (shiftBound (shiftBound h)))
  refine ⟨?_,⟨⟨⟨n,?_⟩,?_⟩,?_⟩⟩ <;>
    simp [Bound,stepper,twice,callK,shift,ren] <;> omega

theorem compileBound {m : S} {ρ k} (h : Scoped n m)
    (ok : ∀ i, i < n → Bound d (ρ i)) (hk : Bound (d+1) k) :
    Bound d (compile m ρ k) := by
  induction m generalizing n d ρ k with
  | var i => exact plugBound hk (ok i h)
  | lam b ih =>
    apply plugBound hk
    apply ih h
    · intro i hi
      cases i with
      | zero => exact Nat.succ_lt_succ (Nat.zero_lt_succ _)
      | succ j => exact shiftBound (shiftBound (ok j (Nat.lt_of_succ_lt_succ hi)))
    · simp [callK,shift,ren,Bound]
  | app f a ih jh =>
    rw [compile]
    apply ih h.1 ok
    apply jh h.2 (fun i e => shiftBound (ok i e))
    exact ⟨⟨Nat.succ_lt_succ (Nat.zero_lt_succ _),Nat.zero_lt_succ _⟩,
      weakBound (weakBound hk)⟩
  | draw => exact plugBound (weakBound hk) (numBound (u := .var 0) (Nat.zero_lt_succ _))

theorem closedSeed {m} (h : Scoped 0 m) : Bound 0 (seed m) :=
  compileBound h (fun _ e => False.elim (Nat.not_lt_zero _ e)) True.intro

#print axioms closedSeed
end Aperture.Pure

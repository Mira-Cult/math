import GradedClocks.Internal.ApertureGradedRank
import TreeOrdinalInterpretation
set_option autoImplicit false
namespace NativeQuery.ClockFiniteLower
open Aperture.Graded Aperture.Tree Ordinal
open NativeQuery.TreeOrdinalInterpretation
noncomputable section

def stateRank (g d : Nat) (full : Bool) (s : State Nat Nat)
    (h : Acc (Edge (clock g d)) s) : Ordinal.{0} :=
  rank (branch (fun op => full || prompt op) s h)

theorem promptStep (g d : Nat) (full : Bool) (x : Box Nat Nat)
    (k : List (Op Nat Nat)) (o : Op Nat Nat) (a : Nat)
    (h : Acc (Edge (clock g d)) (.run x (o::k)))
    (hp : (full || prompt o) = true) :
    stateRank g d full (step (clock g d) x k a o)
      (h.inv (.move x k o a)) + 1 ≤ stateRank g d full (.run x (o::k)) h := by
  unfold stateRank
  rw [unfoldBranch, ite_eq_left hp]
  exact Ordinal.le_iSup (fun n : Nat =>
    rank (branch (fun op => full || prompt op) (step (clock g d) x k n o)
      (h.inv (.move x k o n))) + 1) a

theorem buildRank (g d : Nat) (full : Bool) (p : Nat) (x : Box Nat Nat)
    (l : List (Box Nat Nat)) (k : List (Op Nat Nat))
    (h : Acc (Edge (clock g d)) (.run x (.build p l::k))) :
    (p : Ordinal.{0}) ≤ stateRank g d full (.run x (.build p l::k)) h := by
  induction p generalizing k with
  | zero => exact bot_le
  | succ p ih =>
    have hstep : step (clock g d) x k 2 (.build (p+1) l) =
        .run x (.build p l:: .second p l::k) := rfl
    have hnext : Acc (Edge (clock g d)) (.run x (.build p l:: .second p l::k)) :=
      hstep ▸ h.inv (.move x k (.build (p+1) l) 2)
    have h₁ := ih (.second p l::k) hnext
    have h₂ := promptStep g d full x k (.build (p+1) l) 2 h (by simp [prompt])
    -- transport the child state via the literal feed transition
    have e : stateRank g d full (step (clock g d) x k 2 (.build (p+1) l))
        (h.inv (.move x k (.build (p+1) l) 2)) =
      stateRank g d full (.run x (.build p l:: .second p l::k)) hnext := by
      cases hstep
      rfl
    rw [e] at h₂
    exact_mod_cast (add_le_add h₁ (le_refl (1 : Ordinal.{0}))).trans h₂

theorem omega_le_cap (g d : Nat) (full : Bool) :
    Ordinal.omega0 ≤ rank (cap g d full) := by
  by_contra! hn
  obtain ⟨p,hp⟩ := Ordinal.lt_omega0.mp hn
  let h := accessible (clockStops g d)
  have hs : step (clock g d) .dot [] p.succ .launch =
      .run .dot [.build p.succ [wrap d .dot],.observe] := rfl
  have hc : Acc (Edge (clock g d)) (.run .dot [.build p.succ [wrap d .dot],.observe]) :=
    hs ▸ h.inv (.move .dot [] .launch p.succ)
  have h₁ := buildRank g d full p.succ .dot [wrap d .dot] [.observe] hc
  have h₂ := promptStep g d full .dot [] .launch p.succ h (by simp [prompt])
  have e : stateRank g d full (step (clock g d) .dot [] p.succ .launch)
        (h.inv (.move .dot [] .launch p.succ)) =
      stateRank g d full (.run .dot [.build p.succ [wrap d .dot],.observe]) hc := by
    cases hs
    rfl
  rw [e] at h₂
  have h₃ : (p.succ : Ordinal.{0}) ≤ rank (cap g d full) :=
    h₁.trans ((le_self_add).trans h₂)
  rw [hp] at h₃
  exact (not_le_of_gt (by exact_mod_cast Nat.lt_succ_self p)) h₃

#print axioms promptStep
#print axioms buildRank
#print axioms omega_le_cap
end
end NativeQuery.ClockFiniteLower

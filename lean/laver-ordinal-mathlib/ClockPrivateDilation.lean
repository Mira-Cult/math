import ClockFiniteLower
set_option autoImplicit false
namespace NativeQuery.ClockPrivateDilation
open Aperture.Graded Aperture.Tree Ordinal
open NativeQuery.ClockFiniteLower NativeQuery.TreeOrdinalInterpretation
noncomputable section
abbrev V := Box Nat Nat
abbrev I := Op Nat Nat
abbrev S := State Nat Nat

theorem privateStep (g d : Nat) (x : V) (k : List I) (o : I) (a : Nat)
    (h : prompt o=false) : step (clock g d) x k a o=step (clock g d) x k 0 o := by
  cases o <;> first | rfl | contradiction | (rename_i n f; cases n <;> rfl)

theorem stateRankEq (g d : Nat) (full : Bool) (s t : S) (e : s=t)
    (hs : Acc (Edge (clock g d)) s) (ht : Acc (Edge (clock g d)) t) :
    stateRank g d full s hs=stateRank g d full t ht := by subst t; rfl

theorem fullPrivateBound (g d : Nat) (s : S) (h : Acc (Edge (clock g d)) s) :
    ∃ n : Nat, stateRank g d true s h ≤
      Ordinal.omega0 * stateRank g d false s h + (n : Ordinal.{0}) := by
  induction h with
  | intro s hs ih =>
    cases s with
    | blocked => exact ⟨0,bot_le⟩
    | run x k =>
      cases k with
      | nil => exact ⟨0,bot_le⟩
      | cons o k =>
        let h : Acc (Edge (clock g d)) (.run x (o::k)) := .intro _ hs
        let r := stateRank g d false (.run x (o::k)) h
        have rootFull : stateRank g d true (.run x (o::k)) h =
            ⨆ a : Nat, stateRank g d true _ (h.inv (.move x k o a)) + 1 := by
          unfold stateRank
          rw [unfoldBranch]
          rfl
        by_cases hp : prompt o=true
        · have rchild (a : Nat) : stateRank g d false _ (h.inv (.move x k o a))+1≤r :=
            promptStep g d false x k o a h (by simp [hp])
          refine ⟨0,?_⟩
          rw [Nat.cast_zero,add_zero,rootFull]
          apply Ordinal.iSup_le
          intro a
          obtain ⟨n,hn⟩:=ih _ (.move x k o a)
          have ha : stateRank g d true _ (h.inv (.move x k o a))+1≤
              Ordinal.omega0*(stateRank g d false _ (h.inv (.move x k o a))+1) := by
            rw [mul_add,mul_one]
            refine (add_le_add hn (le_refl _)).trans ?_
            rw [add_assoc]
            apply add_le_add (le_refl _)
            exact le_of_lt (by rw [←Nat.cast_succ]; exact Ordinal.natCast_lt_omega0 _)
          exact ha.trans (mul_le_mul_right (rchild a) _)
        · have hp' : prompt o=false := Bool.eq_false_iff.mpr hp
          let t := step (clock g d) x k 0 o
          let ht := h.inv (.move x k o 0)
          obtain ⟨n,hn⟩ := ih _ (.move x k o 0)
          have r0 : stateRank g d false (.run x (o::k)) h=stateRank g d false t ht := by
            unfold stateRank
            rw [unfoldBranch]
            simp [hp']
            rfl
          refine ⟨n+1,?_⟩
          rw [rootFull,r0,Nat.cast_succ,←add_assoc]
          apply Ordinal.iSup_le
          intro a
          have e : stateRank g d true (step (clock g d) x k a o) (h.inv (.move x k o a)) =
              stateRank g d true t ht := by
            exact stateRankEq g d true _ _ (privateStep g d x k o a hp') _ _
          rw [e]
          exact add_le_add hn (le_refl _)

theorem fullPromptRoot (g d : Nat) (s : S) (x : V) (k : List I) (o : I)
    (e : s=.run x (o::k)) (h : Acc (Edge (clock g d)) s) (hp : prompt o=true) :
    stateRank g d true s h ≤ Ordinal.omega0 * stateRank g d false s h := by
  subst s
  have rootFull : stateRank g d true (.run x (o::k)) h =
      ⨆ a : Nat, stateRank g d true _ (h.inv (.move x k o a)) + 1 := by
    unfold stateRank; rw [unfoldBranch]; rfl
  rw [rootFull]
  apply Ordinal.iSup_le
  intro a
  obtain ⟨n,hn⟩:=fullPrivateBound g d _ (h.inv (.move x k o a))
  have ha : stateRank g d true _ (h.inv (.move x k o a))+1≤
      Ordinal.omega0*(stateRank g d false _ (h.inv (.move x k o a))+1) := by
    rw [mul_add,mul_one]
    refine (add_le_add hn (le_refl _)).trans ?_
    rw [add_assoc]
    apply add_le_add (le_refl _)
    exact le_of_lt (by rw [←Nat.cast_succ]; exact Ordinal.natCast_lt_omega0 _)
  exact ha.trans (mul_le_mul_right (promptStep g d false x k o a h (by simp [hp])) _)

theorem fullClockBound (g d : Nat) :
    rank (cap g d true) ≤ Ordinal.omega0 * rank (cap g d false) :=
  fullPromptRoot g d start .dot [] .launch rfl (accessible (clockStops g d)) rfl

#print axioms fullPrivateBound
#print axioms fullClockBound
end
end NativeQuery.ClockPrivateDilation

import ClockGateOrdinal
set_option autoImplicit false
namespace NativeQuery.ClockGatePaths
open Aperture.Graded Aperture.Tree Ordinal
open NativeQuery.ClockFiniteLower NativeQuery.TreeOrdinalInterpretation
noncomputable section

theorem promptLeFull (g d : Nat) (s : S) (h : Acc (Edge (clock g d)) s) :
    stateRank g d false s h ≤ stateRank g d true s h := by
  induction h with
  | intro s hs ih =>
    cases s with
    | blocked => rfl
    | run x k =>
      cases k with
      | nil => rfl
      | cons o k =>
        unfold stateRank
        rw [unfoldBranch,unfoldBranch]
        simp only [Bool.true_or,Bool.false_or,ite_true]
        split
        · apply Ordinal.iSup_le
          intro a
          exact (add_le_add (ih _ (.move x k o a)) (le_refl _)).trans
            (Ordinal.le_iSup (fun n : Nat => rank (branch (fun op => true || prompt op) (step (clock g d) x k n o) _) + 1) a)
        · exact (ih _ (.move x k o 0)).trans (le_self_add.trans
            (Ordinal.le_iSup (fun n : Nat => rank (branch (fun op => true || prompt op) (step (clock g d) x k n o) _) + 1) 0))

theorem capPowLower (g t j : Nat) :
    Ordinal.omega0 ^ (j : Ordinal.{0}) ≤ rank (cap g (t+4) false) := by
  let d := t+4
  let a := basal d
  let p := 5*j
  let x := gateBox d p [a]
  let s : S := .run x [.observe]
  have path : Path g d start s := by
    change Path g d (.run .dot [.launch]) _
    refine Path.next (p+2) (.inl rfl) ?_
    exact gateBuild g t p .dot [a] 0 rfl (by simp) [.observe]
  let h := accessible (clockStops g d)
  let hx : ObsAcc g d x := path.accessible h
  obtain ⟨ha,_⟩ := gateBase g t p a [] hx
  have hr := gateLower g t j p a [] 0 rfl (by rfl) ha hx
  have hpath := path.rank_le h false
  exact (le_add_self.trans hr).trans hpath

theorem omegaPowOmega_le_cap (g d : Nat) (hd : 4≤d) (full : Bool) :
    Ordinal.omega0 ^ (Ordinal.omega0 : Ordinal.{0}) ≤ rank (cap g d full) := by
  obtain ⟨t,ht⟩ := Nat.exists_eq_add_of_le hd
  rw [Nat.add_comm] at ht
  subst d
  have h : Ordinal.omega0 ^ (Ordinal.omega0 : Ordinal.{0}) ≤ rank (cap g (t+4) false) := by
    apply (Ordinal.opow_le_of_isSuccLimit Ordinal.omega0_ne_zero Ordinal.isSuccLimit_omega0).mpr
    intro b hb
    obtain ⟨n,hn⟩ := Ordinal.lt_omega0.mp hb
    rw [hn]
    exact capPowLower g t n
  cases full with
  | false => exact h
  | true => exact h.trans (promptLeFull g (t+4) start (accessible (clockStops g (t+4))))

#print axioms promptLeFull
#print axioms capPowLower
#print axioms omegaPowOmega_le_cap
end
end NativeQuery.ClockGatePaths

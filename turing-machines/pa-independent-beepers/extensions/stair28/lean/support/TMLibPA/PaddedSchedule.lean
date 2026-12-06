import TMLibPA.EventOrdinal
import BeeperPA.Worm.Plays

/-! Reusable quantitative recurrence criterion for exact no-mark positive
phases traversing the public padded candidate dynamics. No dependence on
an arm table, number of symbols, output geometry or exact restart time. -/

namespace TMLibPA
open BeeperPA.Worm BeeperPA.Ordinal BeeperPA.Ordinal.E0
open BeeperPA.Worm.OrdinalExtra

/-- Data for complete alternating phases of the actual native run. All
times are absolute native primitive clocks, not abstract turn counts. -/
structure PaddedSchedule (Event : Nat → Prop) where
  word : Nat → Worm
  time : Nat → Nat
  raising : ∀ k, time k < time (k+1)
  sizePaid : ∀ k, wormSize (word k) ≤ time k
  positiveStep : ∀ k, isAllZero (word k) = false →
    let (Y,z) := splitTrailingZeros (word k)
    isStripped Y = true ∧
      ∃ m p : Nat, z+1 ≤ m ∧ word (k+1)=cand Y m ++ List.replicate p 0
  positiveQuiet : ∀ k, isAllZero (word k) = false →
    ∀ t, time k ≤ t → t < time (k+1) → ¬Event t
  zeroEvent : ∀ k, isAllZero (word k) = true →
    ∃ t, time k ≤ t ∧ t < time (k+1) ∧ Event t

namespace PaddedSchedule
variable {Event : Nat → Prop} (S : PaddedSchedule Event)

theorem time_mono {k j : Nat} (h : k≤j) : S.time k ≤ S.time j := by
  induction h with
  | refl => exact Nat.le_refl _
  | @step m h ih => exact Nat.le_trans ih (Nat.le_of_lt (S.raising m))

theorem time_ge (k : Nat) : k≤S.time k := by
  induction k with
  | zero => exact Nat.zero_le _
  | succ k ih => have h := S.raising k; omega

theorem next_battle (s : Nat) :
    ∃ D, IsPaddedBattle (fun i => S.word (s+i)) D ∧
      ∀ i < D, isAllZero (S.word (s+i))=false := by
  let W := fun i => S.word (s+i)
  have step (i : Nat) (hp : isAllZero (W i)=false) :
      let (Y,_z) := splitTrailingZeros (W i)
      ∃ m p, W (i+1) = cand Y m ++ List.replicate p 0 := by
    have p := S.positiveStep (s+i) hp
    cases he : splitTrailingZeros (W i) with
    | mk Y z =>
      change splitTrailingZeros (S.word (s+i))=(Y,z) at he
      simp only [he] at p
      obtain ⟨_,m,p,_,eq⟩ := p
      exact ⟨m,p,by simpa only [W,Nat.add_assoc] using eq⟩
  obtain ⟨D,hD,hd⟩ := padded_traj_terminates_aux
    (ord (splitTrailingZeros (W 0)).1) W rfl step
  refine ⟨D,⟨?_,hD⟩,hd⟩
  intro i hi
  simpa only [W,Nat.add_assoc] using S.positiveStep (s+i) (hd i hi)

include S in
theorem recurs : Recurs Event := by
  intro n
  obtain ⟨D,bd,_⟩ := S.next_battle n
  have hit := bd.2
  obtain ⟨t,ht,_,e⟩ := S.zeroEvent (n+D) hit
  have h := S.time_ge (n+D)
  exact ⟨t,by omega,e⟩

theorem quiet_interval (s D : Nat)
    (pos : ∀ i < D, isAllZero (S.word (s+i))=false) :
    ∀ t, S.time s≤t → t<S.time (s+D) → ¬Event t := by
  induction D with
  | zero =>
    intro t low high
    simp at high
    omega
  | succ D ih =>
    intro t low high
    by_cases q : t < S.time (s+D)
    · exact ih (fun i hi => pos i (by omega)) t low q
    · have hd : s+(D+1)=s+D+1 := by omega
      rw [hd] at high
      exact S.positiveQuiet (s+D) (pos D (by omega)) t (by omega) high

/-- Quantitative root criterion; an arbitrary truthful terminal-zero pad
is allowed at the root. The size budget is an *absolute-time* upper. -/
def RootBudget (C d : Nat) : Prop :=
  ∀ K : Nat, ∃ s k p : Nat, K≤k ∧ S.word s = [k] ++ List.replicate p 0 ∧
    S.time s ≤ C*(k+10)^d+C

theorem length_le_wormSize (w : Worm) : w.length ≤ wormSize w := by
  induction w with
  | nil => simp [wormSize]
  | cons x xs ih => simp [wormSize_cons]; omega

/-- Plug in an actually calibrated root palette and get genuine absolute
native quiet intervals beating each epsilon-zero witness bound. -/
theorem longQuiet {C d : Nat} (roots : S.RootBudget C d) :
    HasLongQuietIntervals Event := by
  intro a
  obtain ⟨K,H⟩ := paddedBattle_dominates_F a C d
  obtain ⟨s,k,p,hk,root,tc⟩ := roots K
  obtain ⟨D,before,positive⟩ := S.next_battle s
  have rr : (fun i => S.word (s+i)) 0 = [k]++List.replicate p 0 := by simpa using root
  have huge := H k hk p D (fun i => S.word (s+i)) rr before
  have move := F_mono a tc
  have low := S.sizePaid (s+D)
  have sz := length_le_wormSize (S.word (s+D))
  have size0 : 1 ≤ wormSize (S.word s) := by rw [root,wormSize_append,wormSize_replicate_zero]; simp; omega
  exact ⟨S.time s,S.time (s+D),Nat.le_trans size0 (S.sizePaid s),by omega,S.quiet_interval s D positive⟩

theorem independent {C d : Nat} (grammar : EventFormula Event) (roots : S.RootBudget C d) :
    ¬ BeeperPA.Spec.PA.Derives grammar.recurrence ∧
    ¬ BeeperPA.Spec.PA.Derives (.neg grammar.recurrence) :=
  grammar.independent_of_quiet_and_true (S.longQuiet roots) S.recurs


/-- A reusable structural way to discharge the absolute root-time bound:
fixed restart pad and offset, and a paid polynomial upper on each whole
native step. This works even when different machines pay different clocks. -/
structure CostedRestart where
  offset : Nat
  pad : Nat
  coeff : Nat
  degree : Nat
  restart : ∀ k, isAllZero (S.word k) = true →
    S.word (k+1)=[(S.word k).length+offset]++List.replicate pad 0
  stepBudget : ∀ k, S.time (k+1) ≤ S.time k+coeff*(wormSize (S.word k)+3)^degree

namespace CostedRestart

variable {S} (D : S.CostedRestart)

include D in
theorem wordSize_step (k : Nat) : wormSize (S.word k)+1 ≤ wormSize (S.word (k+1)) := by
  cases h : isAllZero (S.word k) with
  | true =>
    have repr := (isAllZero_iff_replicate _).mp h
    have old : wormSize (S.word k)=(S.word k).length := by
      exact (congrArg wormSize repr).trans (wormSize_replicate_zero _)
    rw [D.restart k h,old,wormSize_append,wormSize_replicate_zero,wormSize_singleton]
    omega
  | false =>
    have step := S.positiveStep k h
    have spec := splitTrailingZeros_spec (S.word k)
    cases he : splitTrailingZeros (S.word k) with
    | mk Y z =>
      simp only [he] at spec step
      obtain ⟨y,m,p,hm,ok⟩ := step
      have old : wormSize (S.word k)=wormSize Y+z := by
        exact (congrArg wormSize spec.1).trans (by rw [wormSize_append,wormSize_replicate_zero])
      rw [ok,old,wormSize_append,wormSize_replicate_zero,wormSize_cand y]
      omega

include D in
theorem wordSize_ge (k : Nat) : k ≤ wormSize (S.word k) := by
  induction k with
  | zero => exact Nat.zero_le _
  | succ k ih => have h := D.wordSize_step k; omega

theorem clock_prefix (k : Nat) :
    S.time k ≤ S.time 0+k*(D.coeff*(wormSize (S.word k)+3)^D.degree) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have step := D.stepBudget k
    have size := D.wordSize_step k
    have h := Nat.pow_le_pow_left (show wormSize (S.word k)+3≤wormSize (S.word (k+1))+3 by omega) D.degree
    have scaled := Nat.mul_le_mul_left D.coeff h
    have mono := Nat.mul_le_mul_left k scaled
    rw [Nat.add_mul,Nat.one_mul]
    omega

/-- A single front end can state a local polynomial cost, not a new
cofinal-root proof. Native totality and cost must still be established for
that particular table. -/
theorem rootBudget_of_costed :
    S.RootBudget (D.coeff*(D.pad+1)^(D.degree+1)+S.time 0) (D.degree+1) := by
  intro K
  obtain ⟨n,hb,_⟩ := S.next_battle K
  let i := K+n
  let s := i+1
  have mark : isAllZero (S.word i)=true := hb.2
  let k := (S.word i).length + D.offset
  have shape : S.word s=[k]++List.replicate D.pad 0 := D.restart i mark
  have len : wormSize (S.word i)=(S.word i).length := by
    have r := (isAllZero_iff_replicate _).mp mark
    exact (congrArg wormSize r).trans (wormSize_replicate_zero _)
  have before := D.wordSize_ge i
  have large : K ≤ k := by dsimp [i,k] at *; omega
  refine ⟨s,k,D.pad,large,shape,?_⟩
  let A := D.pad+1
  let M := k+10
  have sz : wormSize (S.word s)=k+1+D.pad := by
    rw [shape,wormSize_append,wormSize_replicate_zero,wormSize_singleton]
  have bound : wormSize (S.word s)+3 ≤ A*M := by
    have d := Nat.mul_le_mul_left D.pad (show 1 ≤ M by dsimp [M]; omega)
    simp only [Nat.mul_one] at d
    dsimp [M] at d
    rw [sz]
    dsimp [A,M]
    rw [Nat.add_mul,Nat.one_mul]
    omega
  have sb : s≤A*M := Nat.le_trans (D.wordSize_ge s) (by omega)
  have hb := Nat.pow_le_pow_left bound D.degree
  have p := Nat.mul_le_mul sb (Nat.mul_le_mul_left D.coeff hb)
  have rearr :
      A*M*(D.coeff*(A*M)^D.degree) =
        (D.coeff*A^(D.degree+1))*M^(D.degree+1) := by
    rw [Nat.mul_pow,Nat.pow_succ A,Nat.pow_succ M]
    ac_rfl
  rw [rearr] at p
  have pref := D.clock_prefix s
  change S.time s ≤ (D.coeff*A^(D.degree+1)+S.time 0)*M^(D.degree+1)+
    (D.coeff*A^(D.degree+1)+S.time 0)
  rw [Nat.add_mul]
  omega

include D in
theorem independent_of_costed (grammar : EventFormula Event) :
    ¬ BeeperPA.Spec.PA.Derives grammar.recurrence ∧
    ¬ BeeperPA.Spec.PA.Derives (.neg grammar.recurrence) :=
  PaddedSchedule.independent S grammar D.rootBudget_of_costed

end CostedRestart
end PaddedSchedule
end TMLibPA

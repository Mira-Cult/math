import OrdinalAnalysisMathlib.ReadingRanks
import OrdinalAnalysis.SingleAdversary
import OrdinalAnalysis.SingleUpper
set_option autoImplicit false
namespace OrdinalAnalysisMathlib.SingleRanks
open OrdinalAnalysis Ordinal
open ReadingRanks

theorem positivePosition {A : Type} (r : A→A→Prop) [IsWellOrder A r] (x : A) :
    (∃ y, r y x) ↔ 0<Ordinal.typein r x := by
  constructor
  · rintro ⟨y,h⟩
    exact lt_of_le_of_lt zero_le ((Ordinal.typein_lt_typein r).mpr h)
  · intro h
    obtain ⟨y,hy⟩ := Ordinal.typein_surj r (lt_trans h (Ordinal.typein_lt_type r x))
    exact ⟨y,(Ordinal.typein_lt_typein r).mp (by simpa [hy] using h)⟩

/-- Exact positive-block recurrence for single questions. The finite
floor is omega, and the shifted positive block position is δ-1. -/
theorem singleCut {A : Type} (r : A→A→Prop) [IsWellOrder A r]
    (x : A) (_nz : ∃ y, r y x) (a : Ordinal.{0}) :
    Ordinal.omega0+(Ordinal.typein r x-1)≤a ↔
      (∀ n : Nat, (n : Ordinal.{0})≤a) ∧
      ∀ y, r y x → (∃ z, r z y) →
        Order.succ (Ordinal.omega0+(Ordinal.typein r y-1))≤a := by
  constructor
  · intro h
    constructor
    · intro n
      exact (Ordinal.natCast_lt_omega0 n).le.trans ((le_self_add).trans h)
    · intro y hy yp
      apply le_trans _ h
      apply Order.succ_le_iff.mpr
      have ps : 1+(Ordinal.typein r y-1)=Ordinal.typein r y :=
        Ordinal.add_sub_cancel_of_le (by simpa only [Order.succ_eq_add_one,zero_add] using (Order.succ_le_iff.mpr ((positivePosition r y).mp yp)))
      apply add_lt_add_right
      apply Ordinal.lt_sub.mpr
      rw [ps]
      exact (Ordinal.typein_lt_typein r).mpr hy
  · intro h
    have wa := Ordinal.omega0_le.mpr h.1
    by_contra! bad
    have eq := Ordinal.add_sub_cancel_of_le wa
    have lower : a-Ordinal.omega0 < Ordinal.typein r x-1 := by
      apply (add_lt_add_iff_left Ordinal.omega0).mp
      simpa only [eq] using bad
    have epos : 0 < 1+(a-Ordinal.omega0) := by
      exact lt_of_lt_of_le zero_lt_one le_self_add
    have ex : 1+(a-Ordinal.omega0)<Ordinal.typein r x := Ordinal.lt_sub.mp lower
    obtain ⟨y,hy⟩ := Ordinal.typein_surj r (ex.trans (Ordinal.typein_lt_type r x))
    have yp : ∃ z, r z y := (positivePosition r y).mpr (by rwa [hy])
    have yx : r y x := (Ordinal.typein_lt_typein r).mp (by rwa [hy])
    have hs := h.2 y yx yp
    rw [hy,Ordinal.add_sub_cancel,eq] at hs
    exact (not_le_of_gt (Order.lt_succ a)) hs

theorem singleBlockLower {A : Type} {r : Nat→Nat→Prop} [IsWellOrder Nat r]
    (bLt : A→A→Prop) [IsWellOrder A bLt]
    (top : A) (nz : ∃ x, bLt x top) (row : A→Nat→Nat)
    (inc : ∀ b, bLt b top → ∀ i j, i<j → r (row b i) (row b j))
    (cross : ∀ a b, bLt a b → bLt b top → ∀ i j, r (row a i) (row b j))
    (S : (ReadingAdversary.batchProblem r).Strategy)
    (H : (ReadingAdversary.batchProblem r).Correct S)
    (one : SingleAdversary.Single S) :
    Ordinal.omega0+(Ordinal.typein bLt top-1) ≤ strategyRank r S [] := by
  let : WellFounded ((ReadingAdversary.batchProblem r).step S) := ReadingAdversary.correct_wf H
  rw [strategyRank_actual r S H]
  let p : ReadingAdversary.Prefix r := ⟨0,fun _ => 0,by simp⟩
  exact SingleAdversary.block_lower (fun a b c => IsTrans.trans a b c)
    bLt IsWellOrder.wf top (fun a b c => IsTrans.trans a b c) row inc cross S H one
    (fun a b : Ordinal.{0} => a≤b) Order.succ _ (rankRecursion _)
    (fun _ => le_rfl) (fun _ _ _ => le_trans) (fun _ _ => Order.succ_le_succ)
    (fun k => (k : Ordinal.{0})) (fun _ => by simp) (fun k => by rw [Nat.cast_succ,Order.succ_eq_add_one])
    (fun b => Ordinal.omega0+(Ordinal.typein bLt b-1))
    (singleCut bLt) top (Or.inl rfl) nz p p.value []
    (fun _ _ => rfl) .initial (by simp [ReadingAdversary.Within])
    (by intro a ha h; change 0<0 at h; omega)

theorem allInfiniteSingleLower (r : Nat→Nat→Prop) [IsWellOrder Nat r]
    (hinf : Ordinal.omega0≤Ordinal.type r)
    (S : (ReadingAdversary.batchProblem r).Strategy)
    (H : (ReadingAdversary.batchProblem r).Correct S) (one : SingleAdversary.Single S) :
    Ordinal.omega0+(Ordinal.type r/Ordinal.omega0-1) ≤ strategyRank r S [] := by
  let beta := Ordinal.type r/Ordinal.omega0
  let n := remainder (Ordinal.type r)
  let decomp : Ordinal.type r=Ordinal.omega0*beta+n := (quotient_value _).symm
  let D := blockCopy r beta n decomp
  have low := singleBlockLower (· < ·) D.top (positiveBlock r beta (quotient_pos _ hinf) n decomp)
    (actualRow r beta n decomp) (rowInc r beta n decomp) (rowCross r beta n decomp) S H one
  change Ordinal.omega0+(Ordinal.typein (α := (Order.succ beta).ToType) (· < ·)
    (blockIndex beta beta le_rfl)-1)≤strategyRank r S [] at low
  rw [blockIndex_value] at low
  exact low

/-- Relates the shifted block notation to Article 5's preferred formula
B=2+gamma and U=omega+gamma. -/
theorem shiftedBlockFormula (beta : Ordinal.{0}) (h : 0<beta) :
    (2 : Ordinal.{0})+(beta-1)=1+beta := by
  have e : 1+(beta-1)=beta := Ordinal.add_sub_cancel_of_le
    (by simpa only [Order.succ_eq_add_one,zero_add] using (Order.succ_le_iff.mpr h))
  calc
    2+(beta-1) = 1+(1+(beta-1)) := by rw [←add_assoc,one_add_one_eq_two]
    _ = 1+beta := by rw [e]

noncomputable def optimalSingleStrategy (r : Nat→Nat→Prop)
    [DecidableRel r] [IsWellOrder Nat r] :
    (ReadingAdversary.batchProblem r).Strategy := by
  classical
  exact SingleUpper.strategy (blockCopy r (Ordinal.type r/Ordinal.omega0)
    (remainder (Ordinal.type r)) (quotient_value _).symm)

theorem optimalSingleCorrect (r : Nat→Nat→Prop) [DecidableRel r] [IsWellOrder Nat r] :
    (ReadingAdversary.batchProblem r).Correct (optimalSingleStrategy r) := by
  classical
  exact SingleUpper.correct _ IsWellOrder.wf (fun a b c => IsTrans.trans a b c)

theorem optimalSingleIsSingle (r : Nat→Nat→Prop) [DecidableRel r] [IsWellOrder Nat r] :
    SingleAdversary.Single (optimalSingleStrategy r) := by
  classical
  exact SingleUpper.single _

theorem optimalSingleFirst (r : Nat→Nat→Prop) [DecidableRel r] [IsWellOrder Nat r]
    (f : Nat→Nat) (t : (ReadingAdversary.batchProblem r).Transcript) (i : Nat)
    (h : (ReadingAdversary.batchProblem r).Reachable (optimalSingleStrategy r) f t)
    (ans : optimalSingleStrategy r t=.answer i) :
    ¬ r (f (i+1)) (f i) ∧ ∀ j : Nat, j < i → r (f (j+1)) (f j) := by
  classical
  exact SingleUpper.first_output _ (fun a b c => IsTrans.trans a b c) f t i h ans

/-- Actual exact optimum of single-position (not arbitrary batch)
strategies on every infinite numerical well-order. -/
theorem allInfiniteSingleRank (r : Nat→Nat→Prop) [DecidableRel r] [IsWellOrder Nat r]
    (hinf : Ordinal.omega0≤Ordinal.type r) :
    strategyRank r (optimalSingleStrategy r) [] =
      Ordinal.omega0+(Ordinal.type r/Ordinal.omega0-1) := by
  classical
  apply le_antisymm
  · let beta := Ordinal.type r/Ordinal.omega0
    let n := remainder (Ordinal.type r)
    let decomp : Ordinal.type r=Ordinal.omega0*beta+n := (quotient_value _).symm
    let D := blockCopy r beta n decomp
    have H := optimalSingleCorrect r
    let : WellFounded ((ReadingAdversary.batchProblem r).step (SingleUpper.strategy D)) :=
      ReadingAdversary.correct_wf (SingleUpper.correct D IsWellOrder.wf (fun a b c => IsTrans.trans a b c))
    let : WellFounded ((ReadingAdversary.batchProblem r).step (optimalSingleStrategy r)) :=
      ReadingAdversary.correct_wf H
    rw [strategyRank_actual r (optimalSingleStrategy r) H]
    have bound := SingleUpper.rank_upper D (fun a b c => IsTrans.trans a b c)
      (rankRecursion _) (fun _ => le_rfl) (fun _ _ _ => le_trans)
      (fun _ _ => Order.succ_le_succ)
      (fun k => (k : Ordinal.{0})) (fun _ => by simp)
      (fun k => by rw [Nat.cast_succ,Order.succ_eq_add_one])
      IsWellOrder.wf (fun b => Ordinal.omega0+(Ordinal.typein (α := (Order.succ beta).ToType) (· < ·) b-1))
      (singleCut (A := (Order.succ beta).ToType) (· < ·)) (positiveBlock r beta (quotient_pos _ hinf) n decomp)
    change WellFounded.rank ((ReadingAdversary.batchProblem r).step (optimalSingleStrategy r)) [] ≤
      Ordinal.omega0+(Ordinal.typein (α := (Order.succ beta).ToType) (· < ·)
        (blockIndex beta beta le_rfl)-1) at bound
    rw [blockIndex_value] at bound
    exact bound
  · exact allInfiniteSingleLower r hinf _ (optimalSingleCorrect r) (optimalSingleIsSingle r)

noncomputable def allInfiniteSingleOptimality (r : Nat→Nat→Prop) [DecidableRel r] [IsWellOrder Nat r]
    (hinf : Ordinal.omega0≤Ordinal.type r) :
    Capability.Strategy.RestrictedStrategyOptimality (ReadingAdversary.batchProblem r)
      (· ≤ ·) Order.succ (strategyRank r) (strategyRanks r) SingleAdversary.Single :=
  ⟨optimalSingleStrategy r,optimalSingleCorrect r,optimalSingleIsSingle r,fun S h one =>
    (allInfiniteSingleRank r hinf).le.trans (allInfiniteSingleLower r hinf S h one)⟩

#print axioms allInfiniteSingleRank
#print axioms allInfiniteSingleOptimality
#print axioms optimalSingleFirst
#print axioms shiftedBlockFormula
#print axioms singleCut
#print axioms allInfiniteSingleLower
end OrdinalAnalysisMathlib.SingleRanks

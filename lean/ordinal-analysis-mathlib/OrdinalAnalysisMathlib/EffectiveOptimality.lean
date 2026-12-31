import OrdinalAnalysisMathlib.EffectiveBridge
import OrdinalAnalysisMathlib.EffectiveUpper
import OrdinalAnalysisMathlib.SingleRanks
import OrdinalAnalysis.EffectiveSingle

set_option autoImplicit false
namespace OrdinalAnalysisMathlib.EffectiveRanks
open OrdinalAnalysis EffectivePosition Ordinal
open ReadingRanks

theorem rawBounded_realizes {O : Set (Nat→.Nat)} (lt : Nat→Nat→Prop) [DecidableRel lt]
    (hc : Computable₂ (fun x y => decide (lt x y))) (b : Nat→Nat)
    (hb : ComputableIn O b) : OracleComputableStrategy O (FinitePosition.strategy lt b) :=
  ⟨rawBounded lt b,rawBounded_computable lt hc b hb,rawBounded_matches lt b⟩

theorem swapIdxRaw_eq (i : Nat) : swapIdxRaw i=EffectiveSingle.swapIndex i := by
  cases i with
  | zero => rfl
  | succ i =>
    cases i with
    | zero => rfl
    | succ i => rfl

theorem swapRaw_eq (xs : List Nat) : swapRaw xs=EffectiveSingle.swapFirst xs := by
  cases xs with
  | nil => rfl
  | cons a xs =>
    cases xs with
    | nil => rfl
    | cons b xs => simp [swapRaw,EffectiveSingle.swapFirst,lookup]

theorem rawReplies_erase {lt : Nat→Nat→Prop} (t : (ReadingAdversary.batchProblem lt).Transcript) :
    rawReplies (erase t)=EffectiveSingle.replies t := by
  simp [rawReplies,erase,EffectiveSingle.replies,List.map_map,Function.comp_def]
  intro a b _
  cases b <;> rfl

theorem rawSingle_matches (lt : Nat→Nat→Prop) [DecidableRel lt]
    (t : (ReadingAdversary.batchProblem lt).Transcript) :
    rawSingle lt (erase t)=fullAction (EffectiveSingle.strategy lt) t := by
  have len : (erase t).length=t.length := by simp [erase]
  simp only [rawSingle,rawSingleRequest,len,swapIdxRaw_eq,swapRaw_eq,rawReplies_erase,fullAction,
    EffectiveSingle.strategy]
  have eq : FinitePosition.findFailure lt (EffectiveSingle.swapFirst (EffectiveSingle.replies t)) =
      BatchedUpper.firstFail lt (EffectiveSingle.swapFirst (EffectiveSingle.replies t)) := rfl
  rw [eq]
  split <;> simp_all [EffectiveSingle.one]
  split <;> simp_all

theorem effectiveSingle_realizes {O : Set (Nat→.Nat)} (lt : Nat→Nat→Prop) [DecidableRel lt]
    (hc : Computable₂ (fun x y => decide (lt x y))) :
    OracleComputableStrategy O (EffectiveSingle.strategy lt) :=
  ⟨rawSingle lt,(rawSingle_computable lt hc).computableIn,rawSingle_matches lt⟩

theorem omegaPlusOne_quotient (lt : Nat→Nat→Prop) [IsWellOrder Nat lt]
    (order : Ordinal.type lt=Ordinal.omega0+1) : Ordinal.type lt/Ordinal.omega0=1 := by
  rw [order]
  calc
    (Ordinal.omega0+1)/Ordinal.omega0=(Ordinal.omega0*1+1)/Ordinal.omega0 := by rw [mul_one]
    _ = 1+1/Ordinal.omega0 := Ordinal.mul_add_div 1 Ordinal.omega0_ne_zero 1
    _ = 1 := by rw [Ordinal.div_eq_zero_of_lt Ordinal.one_lt_omega0,add_zero]

theorem omegaPlusOne_infinite (lt : Nat→Nat→Prop) [IsWellOrder Nat lt]
    (order : Ordinal.type lt=Ordinal.omega0+1) : Ordinal.omega0≤Ordinal.type lt := by
  rw [order]
  exact le_self_add

theorem effectiveSingle_rank (lt : Nat→Nat→Prop) [DecidableRel lt] [IsWellOrder Nat lt]
    (order : Ordinal.type lt=Ordinal.omega0+1) :
    strategyRank lt (EffectiveSingle.strategy lt) []=Ordinal.omega0 := by
  let D := actualOmegaCopy lt order
  have H := EffectiveSingle.correct D.toOmegaCopy
  apply le_antisymm
  · exact EffectiveSingle.rank_upper D.toOmegaCopy (exactStrategyRank lt _ H)
      (fun _ _ _ => le_trans) (fun _ _ => Order.succ_le_succ)
      (fun k => (k : Ordinal.{0})) (fun k => by rw [Nat.cast_succ,Order.succ_eq_add_one])
      Ordinal.omega0 (fun k => (Ordinal.natCast_lt_omega0 k).le)
  · have h := SingleRanks.allInfiniteSingleLower lt (omegaPlusOne_infinite lt order)
      (EffectiveSingle.strategy lt) H (EffectiveSingle.single lt)
    simpa only [omegaPlusOne_quotient lt order,Ordinal.sub_self,add_zero] using h

/-- Exactly the effective single-query optimum for omega+1, relative
to every oracle set: the selected strategy is in fact computable
without an auxiliary oracle. -/
noncomputable def effectiveSingleOptimality (lt : Nat→Nat→Prop)
    [DecidableRel lt] [IsWellOrder Nat lt] (order : Ordinal.type lt=Ordinal.omega0+1)
    (hc : Computable₂ (fun x y => decide (lt x y))) (O : Set (Nat→.Nat)) :
    Capability.Strategy.RestrictedStrategyOptimality (ReadingAdversary.batchProblem lt)
      (· ≤ ·) Order.succ (strategyRank lt) (strategyRanks lt)
      (fun S => OracleComputableStrategy O S ∧ SingleAdversary.Single S) := by
  refine ⟨EffectiveSingle.strategy lt,EffectiveSingle.correct (actualOmegaCopy lt order).toOmegaCopy,
    ⟨effectiveSingle_realizes lt hc,EffectiveSingle.single lt⟩,?_⟩
  intro S h one
  rw [effectiveSingle_rank lt order]
  have low := SingleRanks.allInfiniteSingleLower lt (omegaPlusOne_infinite lt order) S h one.2
  simpa only [omegaPlusOne_quotient lt order,Ordinal.sub_self,add_zero] using low

/-- Finite-position bound implies an effective batch strategy of exact
rank two. It is a genuine full-output oracle computation. -/
theorem omegaPlusOneSufficiency {O : Set (Nat→.Nat)}
    (lt : Nat→Nat→Prop) [DecidableRel lt] [IsWellOrder Nat lt]
    (order : Ordinal.type lt=Ordinal.omega0+1)
    (hc : Computable₂ (fun x y => decide (lt x y))) (b : Nat→Nat)
    (hb : ComputableIn O b)
    (bound : ∀ x, x≠omegaTop lt order → omegaPosition lt order x≤b x) :
    OracleComputableStrategy O (FinitePosition.strategy lt b) ∧
      (ReadingAdversary.batchProblem lt).Correct (FinitePosition.strategy lt b) ∧
      strategyRank lt (FinitePosition.strategy lt b) []=2 := by
  let D := actualOmegaCopy lt order
  have H := FinitePosition.correct D.toOmegaCopy b bound
  refine ⟨rawBounded_realizes lt hc b hb,H,?_⟩
  rw [strategyRank_actual lt _ H]
  exact finitePositionExact D.toOmegaCopy b bound D.point
    (fun i j hij => D.order_of_pos _ _ (D.point_ne_top i) (D.point_ne_top j)
      (by rw [D.point_position,D.point_position];exact hij))

/-- Oracle-computable batch dichotomy on every omega+1 presentation.
The two alternatives have actual witnessed strategies attaining the
lower bound over the full realization family. -/
theorem effectiveBatchDichotomy (lt : Nat→Nat→Prop) [DecidableRel lt]
    [IsWellOrder Nat lt] (order : Ordinal.type lt=Ordinal.omega0+1)
    (hc : Computable₂ (fun x y => decide (lt x y))) (O : Set (Nat→.Nat)) :
    ((∃ b : Nat→Nat, ComputableIn O b ∧
      ∀ x, x≠omegaTop lt order → omegaPosition lt order x≤b x) →
      ∃ W : Capability.Strategy.RestrictedStrategyOptimality (ReadingAdversary.batchProblem lt)
        (· ≤ ·) Order.succ (strategyRank lt) (strategyRanks lt) (OracleComputableStrategy O),
        strategyRank lt W.strategy []=2) ∧
    ((¬∃ b : Nat→Nat, ComputableIn O b ∧
      ∀ x, x≠omegaTop lt order → omegaPosition lt order x≤b x) →
      ∃ W : Capability.Strategy.RestrictedStrategyOptimality (ReadingAdversary.batchProblem lt)
        (· ≤ ·) Order.succ (strategyRank lt) (strategyRanks lt) (OracleComputableStrategy O),
        strategyRank lt W.strategy []=Ordinal.omega0) := by
  constructor
  · rintro ⟨b,hb,bound⟩
    obtain ⟨code,H,rank⟩ := omegaPlusOneSufficiency lt order hc b hb bound
    refine ⟨⟨FinitePosition.strategy lt b,H,code,?_⟩,rank⟩
    intro S h _
    rw [rank,strategyRank_actual lt S h]
    let D := actualOmegaCopy lt order
    exact batchTwoLower S h D.point (fun i j hij =>
      D.order_of_pos _ _ (D.point_ne_top i) (D.point_ne_top j)
        (by rw [D.point_position,D.point_position];exact hij))
  · intro no
    have rank := effectiveSingle_rank lt order
    refine ⟨⟨EffectiveSingle.strategy lt,EffectiveSingle.correct (actualOmegaCopy lt order).toOmegaCopy,
      effectiveSingle_realizes lt hc,?_⟩,rank⟩
    intro S h effective
    rw [rank]
    apply le_of_not_gt
    intro fin
    exact no (omegaPlusOneNecessity order hc S h effective fin)

#print axioms effectiveSingle_rank
#print axioms effectiveSingleOptimality
#print axioms omegaPlusOneSufficiency
#print axioms effectiveBatchDichotomy
end OrdinalAnalysisMathlib.EffectiveRanks

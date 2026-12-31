import NativeQueryComputability.SourceExchangePlanCode
namespace NativeQuery.SourceExchangePlanCode
open Z3Source Aperture.Tier.Source Aperture.Tier.Source.Exchange
open NativeQuery.SourceExchangePlan NativeQuery.SourceExchangeEnvironment
abbrev GoodPair (p : PairPlan) := Good p.1 ∧ Good p.2

theorem impGood {p q : PairPlan} (hp : GoodPair p) (hq : GoodPair q) : GoodPair (impP p q) :=
  ⟨⟨hp.2,hq.1⟩,⟨hp.1,hq.2⟩⟩
theorem negGood {p : PairPlan} (hp : GoodPair p) : GoodPair (negP p) := impGood hp ⟨trivial,trivial⟩
theorem andGood {p q : PairPlan} (hp : GoodPair p) (hq : GoodPair q) : GoodPair (andP p q) :=
  negGood (impGood hp (negGood hq))
theorem orGood {p q : PairPlan} (hp : GoodPair p) (hq : GoodPair q) : GoodPair (orP p q) :=
  impGood (negGood hp) (negGood (negGood hq))
theorem iffGood {p q : PairPlan} (hp : GoodPair p) (hq : GoodPair q) : GoodPair (iffP p q) :=
  andGood (impGood hp hq) (impGood hq hp)
theorem allGood (s : SortTy) {p : PairPlan} (hp : GoodPair p) : GoodPair (allP s p) := by
  cases s <;> exact hp
theorem exGood (s : SortTy) {p : PairPlan} (hp : GoodPair p) : GoodPair (exP s p) := negGood (allGood s (negGood hp))
theorem lowGood (i j : Nat) (t : NumTm) : GoodPair (lowP i j t) := by
  unfold lowP
  split
  · exact ⟨trivial,trivial⟩
  · exact ⟨⟨Or.inl ⟨t,i,rfl⟩,Or.inl ⟨t,j,rfl⟩⟩,⟨Or.inl ⟨t,i,rfl⟩,Or.inl ⟨t,j,rfl⟩⟩⟩
theorem higherGood (t : SortTy) (i j x y : Nat) : GoodPair (higherP t i j x y) := by
  have m : GoodPair (bothP (member t i x) (member t j y) (.arg t i j x)) :=
    ⟨⟨Or.inr ⟨t,i,x,rfl⟩,Or.inr ⟨t,j,y,rfl⟩⟩,⟨Or.inr ⟨t,i,x,rfl⟩,Or.inr ⟨t,j,y,rfl⟩⟩⟩
  unfold higherP
  split
  · split
    · exact ⟨trivial,trivial⟩
    · exact m
  · exact m

theorem changeGood (p : PairEnv) (a : Fm) : GoodPair (changeP p a) := by
  induction a generalizing p with
  | bot=>exact ⟨trivial,trivial⟩
  | eq s x y=>
    cases s with
    | nat=>exact ⟨trivial,trivial⟩
    | set t=>
      cases t <;> cases x <;> cases y
      all_goals first | exact ⟨trivial,trivial⟩ | exact allGood _ (iffGood (lowGood _ _ _) (lowGood _ _ _)) | exact allGood _ (iffGood (higherGood _ _ _ _ _) (higherGood _ _ _ _ _))
  | mem s x y=>
    cases s <;> cases x <;> cases y
    all_goals first | exact ⟨trivial,trivial⟩ | exact lowGood _ _ _ | exact higherGood _ _ _ _ _
  | neg a ih=>exact negGood (ih p)
  | imp a b ia ib=>exact impGood (ia p) (ib p)
  | and a b ia ib=>exact andGood (ia p) (ib p)
  | or a b ia ib=>exact orGood (ia p) (ib p)
  | all s a ih=>exact allGood s (ih (belowPair p s))
  | ex s a ih=>exact exGood s (ih (belowPair p s))
#print axioms changeGood
end NativeQuery.SourceExchangePlanCode

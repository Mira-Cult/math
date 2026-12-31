import OrdinalAnalysisMathlib.ReadingRanks
import OrdinalAnalysis.EffectivePosition
set_option autoImplicit false
namespace OrdinalAnalysisMathlib.EffectiveRanks
open OrdinalAnalysis EffectivePosition Ordinal
/-- Finite depth follows from genuine ordinal rank and every actual oracle's
reachable transcript, not a separate hypothesis on executions. -/
theorem rank_depth {lt : Nat→Nat→Prop}
    (S : (ReadingAdversary.batchProblem lt).Strategy)
    (H : (ReadingAdversary.batchProblem lt).Correct S)
    (r : Nat) (root : ReadingRanks.strategyRank lt S []≤(r : Ordinal.{0})) :
    ∀ f t, (ReadingAdversary.batchProblem lt).Reachable S f t → t.length≤r := by
  intro f t ht
  let rank := ReadingRanks.strategyRank lt S
  have R := ReadingRanks.exactStrategyRank lt S H
  have bound : rank t+(t.length : Ordinal.{0})≤rank [] := by
    induction ht with
    | initial => simp
    | @query t q hr hq ih =>
      let u : (ReadingAdversary.batchProblem lt).Transcript := t++[(q,(ReadingAdversary.batchProblem lt).respond f q)]
      have hs : (ReadingAdversary.batchProblem lt).step S u t := ⟨f,q,hr,hq,rfl⟩
      have h := (R.exact t _).mp le_rfl u hs
      change Order.succ (rank u)≤rank t at h
      change rank u+(u.length : Ordinal.{0})≤rank []
      have len : u.length=t.length+1 := by simp [u]
      calc
        _ = Order.succ (rank u)+(t.length : Ordinal.{0}) := by
          rw [len,Nat.cast_succ,Order.succ_eq_add_one,add_assoc,←Nat.cast_add_one_comm]
        _ ≤ rank t+(t.length : Ordinal.{0}) := add_le_add_left h _
        _ ≤ _ := ih
  exact_mod_cast (le_add_self.trans (bound.trans root))


noncomputable def omegaTop (r : Nat→Nat→Prop) [IsWellOrder Nat r]
    (order : Ordinal.type r=Ordinal.omega0+1) : Nat :=
  Ordinal.enum r ⟨Ordinal.omega0,by rw [order]; simp⟩

theorem omegaTop_value (r : Nat→Nat→Prop) [IsWellOrder Nat r]
    (order : Ordinal.type r=Ordinal.omega0+1) :
    Ordinal.typein r (omegaTop r order)=Ordinal.omega0 :=
  Ordinal.typein_enum _ _

theorem finitePosition_lt (r : Nat→Nat→Prop) [IsWellOrder Nat r]
    (order : Ordinal.type r=Ordinal.omega0+1) (x : Nat)
    (hx : x≠omegaTop r order) : Ordinal.typein r x<Ordinal.omega0 := by
  have h := Ordinal.typein_lt_type r x
  rw [order,←Order.succ_eq_add_one,Order.lt_succ_iff] at h
  rcases h.eq_or_lt with e | e
  · exact False.elim (hx (Ordinal.typein_injective r (e.trans (omegaTop_value r order).symm)))
  · exact e

noncomputable def omegaPosition (r : Nat→Nat→Prop) [IsWellOrder Nat r]
    (order : Ordinal.type r=Ordinal.omega0+1) (x : Nat) : Nat := by
  classical
  exact if h : x≠omegaTop r order then
    Classical.choose (Ordinal.lt_omega0.mp (finitePosition_lt r order x h)) else 0

theorem omegaPosition_value (r : Nat→Nat→Prop) [IsWellOrder Nat r]
    (order : Ordinal.type r=Ordinal.omega0+1) (x : Nat)
    (hx : x≠omegaTop r order) :
    Ordinal.typein r x=(omegaPosition r order x : Ordinal.{0}) := by
  classical
  unfold omegaPosition
  rw [dite_eq_left hx]
  exact Classical.choose_spec (Ordinal.lt_omega0.mp (finitePosition_lt r order x hx))

noncomputable def omegaPoint (r : Nat→Nat→Prop) [IsWellOrder Nat r]
    (order : Ordinal.type r=Ordinal.omega0+1) (k : Nat) : Nat :=
  Ordinal.enum r ⟨k,by rw [order]; exact (Ordinal.natCast_lt_omega0 k).trans (by simp)⟩

theorem omegaPoint_value (r : Nat→Nat→Prop) [IsWellOrder Nat r]
    (order : Ordinal.type r=Ordinal.omega0+1) (k : Nat) :
    Ordinal.typein r (omegaPoint r order k)=(k : Ordinal.{0}) :=
  Ordinal.typein_enum _ _

/-- Every concrete numerical presentation of omega+1 has the independent
position/point dictionary used by the effective necessity theorem. -/
noncomputable def actualOmegaCopy (r : Nat→Nat→Prop) [IsWellOrder Nat r]
    (order : Ordinal.type r=Ordinal.omega0+1) : Copy r := by
  classical
  have point_ne : ∀ k, omegaPoint r order k≠omegaTop r order := by
    intro k e
    have h := congrArg (Ordinal.typein r) e
    rw [omegaPoint_value,omegaTop_value] at h
    exact (Ordinal.natCast_lt_omega0 k).ne h
  refine ⟨⟨omegaTop r order,omegaPosition r order,?_,?_⟩,
    omegaPoint r order,point_ne,?_,?_,?_⟩
  · intro x h
    have h' := (Ordinal.typein_lt_typein r).mpr h
    rw [omegaTop_value] at h'
    have hx := Ordinal.typein_lt_type r x
    rw [order,←Order.succ_eq_add_one,Order.lt_succ_iff] at hx
    exact (not_lt_of_ge hx) h'
  · intro x y hx hy h
    have h' := (Ordinal.typein_lt_typein r).mpr h
    rw [omegaPosition_value r order x hx,omegaPosition_value r order y hy] at h'
    exact_mod_cast h'
  · intro k
    have e := omegaPosition_value r order _ (point_ne k)
    rw [omegaPoint_value] at e
    exact_mod_cast e.symm
  · intro x hx
    apply Ordinal.typein_injective r
    rw [omegaPoint_value,omegaPosition_value r order x hx]
  · intro x y hx hy pos
    apply (Ordinal.typein_lt_typein r).mp
    rw [omegaPosition_value r order x hx,omegaPosition_value r order y hy]
    exact_mod_cast pos


#print axioms rank_depth
#print axioms actualOmegaCopy
end OrdinalAnalysisMathlib.EffectiveRanks

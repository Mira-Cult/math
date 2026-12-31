import OrdinalAnalysisAdaptersBuchholzMathlib436.UBoundary
import ParameterFreeReaders.BuchholzUFinite

/-! A checked finite-cut ordinary upper bound for the actual U operator,
separate from literal object-theory well-order proofs. -/
set_option autoImplicit false
namespace ClassicalBuchholz.UBoundary
open Ordinal Order Set
open scoped Ordinal
open ParameterFreeReaders.Buchholz ParameterFreeReaders.Buchholz.Relative

instance cutArgWO (m : Nat) : IsWellOrder (CutArg m) (@cutLT m) where
  trichotomous a b hab hba := by
    rcases trichotomy a.val b.val with h|h|h
    · exact False.elim (hab h)
    · exact Subtype.ext h
    · exact False.elim (hba h)
  wf := cutWF m

noncomputable def finiteType (N : Nat) : Ord := Ordinal.type (@cutLT (finiteIndex N))

noncomputable def finiteIntervalCollapse (N : Nat) :
    FiniteCollapse (fun x y : Set.Iio (finiteType N) => x.val<y.val) N := by
  let e := Ordinal.enum (@cutLT (finiteIndex N))
  exact finiteTransport (finiteUpper N) e.symm e (fun x=>e.symm_apply_apply x)
    (fun x=>e.apply_symm_apply x) (fun x y=>e.symm.map_rel_iff.symm)

private def asFresh {m : Nat} (a : CutArg m) : FreshCut m := by
  let t := D 0 a.val
  have hc : CountableWord t := ⟨a.property.1,.index (by decide)⟩
  have hb : Bounded m t := ⟨Nat.zero_le _,a.property.2,trivial⟩
  exact ⟨t,hc.1,fresh_of_bounded hc hb⟩

theorem finiteType_le_benchmark (N : Nat) : finiteType N≤benchmark (finiteIndex N) := by
  let m := finiteIndex N
  have hm : 0<m := by unfold m finiteIndex; omega
  let f : Set.Iio (finiteType N)→FreshCut m := fun x=>asFresh ((Ordinal.enum (@cutLT m)) x)
  apply interval_le (fun x=>⟨value m (f x).val,fresh_value_lt hm (f x)⟩)
  intro x y h
  exact (fresh_compare (f x) (f y)).mp (.arg ((Ordinal.enum (@cutLT m)).map_rel_iff.mpr h))

theorem benchmark_lt_union (m : Nat) (hm : 0<m) : benchmark m<unionBenchmark := by
  let t : CountableTerm := ⟨freshMarker m,freshMarker_countable m⟩
  have h : benchmark m≤unionValue t.val := by
    by_contra! bad
    obtain ⟨s,hs⟩ := fresh_surjective bad
    let u : CountableTerm := ⟨s.val,fresh_below_countable m s.property⟩
    have hv : unionValue u.val=unionValue t.val :=
      (unionValue_eq hm u.property.1 (fresh_bounded s.property)).trans hs
    have lt := (unionValue_compare u t).mp s.property.2
    exact lt.ne hv
  exact h.trans_lt (unionValue_lt t)

def HasFiniteCollapse (N : Nat) (o : Ord) : Prop :=
  Nonempty (FiniteCollapse (fun x y : Set.Iio o => x.val<y.val) N)

noncomputable def finiteBHOrdinal (N : Nat) : Ord := sInf {o | HasFiniteCollapse N o}

theorem finiteHasCollapse (N : Nat) : HasFiniteCollapse N (finiteBHOrdinal N) :=
  csInf_mem (s := {o | HasFiniteCollapse N o}) ⟨finiteType N,⟨finiteIntervalCollapse N⟩⟩

theorem finiteBH_le (N : Nat) : finiteBHOrdinal N≤benchmark (finiteIndex N) :=
  (csInf_le' (s := {o | HasFiniteCollapse N o}) ⟨finiteIntervalCollapse N⟩).trans
    (finiteType_le_benchmark N)

theorem finiteBH_lt_full (N : Nat) : finiteBHOrdinal N<Full.psi (some 0) Full.omegaMarker := by
  rw [←Full.union_eq_full]
  exact (finiteBH_le N).trans_lt (benchmark_lt_union _ (by unfold finiteIndex; omega))

#print axioms finiteIntervalCollapse
#print axioms finiteType_le_benchmark
#print axioms finiteHasCollapse
#print axioms finiteBH_le
#print axioms finiteBH_lt_full
end ClassicalBuchholz.UBoundary

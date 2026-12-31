import ParameterFreeReaders.BuchholzUTransport
import OrdinalAnalysisAdaptersBuchholzMathlib436.OmegaBoundary

/-! Exact ordinary least Bachmann–Howard collapse ordinal of the paper's
specific positive-index operator U. Its labels and collapse inequalities
were defined on relative finite syntax independently of any proof system. -/
set_option autoImplicit false
namespace ClassicalBuchholz.UBoundary
open Ordinal Order Set
open scoped Ordinal
open ParameterFreeReaders.Buchholz ParameterFreeReaders.Buchholz.Relative

/-- A strict ordinal-valued map on an ordinal's initial segment cannot
lower any point. This avoids a universe-lift argument for the ordinal
interval carrier. -/
theorem point_bound {a : Ord} (f : Set.Iio a→Ord)
    (h : ∀ x y : Set.Iio a, x.val<y.val→f x<f y) :
    ∀ (x : Ord) (hx : x<a), x≤f ⟨x,hx⟩ := by
  intro x
  induction x using WellFoundedLT.induction with
  | ind x ih =>
    intro hx
    by_contra! bad
    let y := f ⟨x,hx⟩
    have hy : y<x := bad
    have hya : y<a := hy.trans hx
    have h1 := ih y hy hya
    have h2 := h ⟨y,hya⟩ ⟨x,hx⟩ hy
    exact h2.not_ge h1

theorem interval_le {a b : Ord} (f : Set.Iio a→Set.Iio b)
    (h : ∀ x y : Set.Iio a, x.val<y.val→(f x).val<(f y).val) : a≤b := by
  by_contra! hb
  exact (f ⟨b,hb⟩).property.not_ge (point_bound (fun x=>(f x).val) h b hb)

noncomputable def fromOrd (m : Nat) (x : Set.Iio (benchmark m)) : FreshCut m :=
  Classical.choose (fresh_surjective x.property)

theorem fromOrd_value (m : Nat) (x : Set.Iio (benchmark m)) :
    value m (fromOrd m x).val=x.val :=
  Classical.choose_spec (fresh_surjective x.property)

theorem fromOrd_strict (m : Nat) (x y : Set.Iio (benchmark m)) (h : x.val<y.val) :
    ParameterFreeReaders.Buchholz.LT (fromOrd m x).val (fromOrd m y).val := by
  apply (fresh_compare _ _).mpr
  rwa [fromOrd_value,fromOrd_value]

/-- Every U collapse on an ordinary ordinal interval has order type at
least every finite-index benchmark. -/
theorem benchmark_le_of_collapse {o : Ord}
    (C : Collapse (fun x y : Set.Iio o => x.val<y.val)) (m : Nat) :
    benchmark m≤o := by
  have hm : 0<m+1 := Nat.zero_lt_succ _
  let f : Set.Iio (benchmark m)→CutArg (m+1) := fun x =>
    freshArg m (fromOrd m x).val (fromOrd m x).property.1 (fresh_bounded (fromOrd m x).property)
  apply interval_le (fun x=>lowerValue hm C (f x))
  intro x y h
  exact lowerValue_strict hm C _ _ (freshArg_strict (fromOrd_strict m x y h))

theorem union_le_of_collapse {o : Ord} (C : Collapse (fun x y : Set.Iio o => x.val<y.val)) :
    unionBenchmark≤o := by
  apply Ordinal.iSup_le
  intro n
  exact benchmark_le_of_collapse C (n+1)

instance principalWO : IsWellOrder PrincipalArg argLT where
  trichotomous a b hab hba := by
    rcases trichotomy a.val b.val with h|h|h
    · exact False.elim (hab h)
    · exact Subtype.ext h
    · exact False.elim (hba h)
  wf := by
    let f : PrincipalArg→CountableTerm := fun a=>⟨D 0 a.val,a.property,.index (by decide)⟩
    exact Subrelation.wf (fun h=>ParameterFreeReaders.Buchholz.LT.arg h) (InvImage.wf f countableWF)

noncomputable def principalType : Ord := Ordinal.type argLT

noncomputable def principalIntervalCollapse :
    Collapse (fun x y : Set.Iio principalType => x.val<y.val) := by
  let e := Ordinal.enum argLT
  exact transport upperCollapse e.symm e (fun x=>e.symm_apply_apply x)
    (fun x=>e.apply_symm_apply x) (fun x y=>e.symm.map_rel_iff.symm)

theorem principalType_le : principalType≤unionBenchmark := by
  let f : Set.Iio principalType→CountableTerm := fun x=>
    ⟨D 0 ((Ordinal.enum argLT) x).val,((Ordinal.enum argLT) x).property,.index (by decide)⟩
  apply interval_le (fun x=>⟨unionValue (f x).val,unionValue_lt (f x)⟩)
  intro x y h
  exact (unionValue_compare (f x) (f y)).mp
    (.arg ((Ordinal.enum argLT).map_rel_iff.mpr h))

theorem principalType_exact : principalType=unionBenchmark :=
  le_antisymm principalType_le (union_le_of_collapse principalIntervalCollapse)

/-- The defining universal property of the ordinary least BH collapse
ordinal: admit a collapse into its initial segment and be no greater
than any other ordinal admitting such a collapse. -/
def HasCollapse (o : Ord) : Prop :=
  Nonempty (Collapse (fun x y : Set.Iio o => x.val<y.val))

noncomputable def bhOrdinal : Ord := sInf {o | HasCollapse o}

theorem hasCollapse_union : HasCollapse unionBenchmark := by
  rw [←principalType_exact]
  exact ⟨principalIntervalCollapse⟩

theorem bh_exact : bhOrdinal = Full.psi (some 0) Full.omegaMarker := by
  rw [←Full.union_eq_full]
  apply le_antisymm
  · exact csInf_le' (s := {o | HasCollapse o}) hasCollapse_union
  · have h : bhOrdinal∈({o | HasCollapse o} : Set Ord) :=
      csInf_mem ⟨unionBenchmark,hasCollapse_union⟩
    obtain ⟨C⟩ := h
    exact union_le_of_collapse C

theorem leastCollapse : HasCollapse (Full.psi (some 0) Full.omegaMarker) ∧
    ∀ o : Ord, HasCollapse o → Full.psi (some 0) Full.omegaMarker≤o := by
  rw [←Full.union_eq_full]
  refine ⟨hasCollapse_union,?_⟩
  intro o ⟨C⟩
  exact union_le_of_collapse C

#print axioms benchmark_le_of_collapse
#print axioms principalType_exact
#print axioms bh_exact
#print axioms leastCollapse
end ClassicalBuchholz.UBoundary

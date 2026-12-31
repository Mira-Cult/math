import Mathlib.SetTheory.Ordinal.CantorNormalForm

set_option autoImplicit false
namespace OrdinalAnalysisMathlib.VectorOrdinal
open Ordinal Finsupp

noncomputable section

/-- Split a finite coefficient vector into its strict upper and lower
parts at a selected exponent, retaining the coefficient at that point. -/
theorem splitAt (f : Ordinal.{0} →₀ Ordinal.{0}) (e : Ordinal.{0}) :
    f = f.filter (fun j=>e<j) + Finsupp.single e (f e) + f.filter (fun j=>j<e) := by
  classical
  ext j
  rcases lt_trichotomy j e with lower|eq|upper
  · simp [lower,lower.ne',not_lt_of_ge lower.le]
  · subst j
    simp
  · simp [upper,upper.ne',not_lt_of_ge upper.le]

theorem evalSplit (b : Ordinal.{0}) (f : Ordinal.{0} →₀ Ordinal.{0}) (e : Ordinal.{0}) :
    CNF.eval b f = CNF.eval b (f.filter (fun j=>e<j)) + b^e*f e + CNF.eval b (f.filter (fun j=>j<e)) := by
  classical
  conv_lhs => rw [splitAt f e]
  rw [CNF.eval_add, CNF.eval_add, CNF.eval_single]
  · intro j hj k hk
    have jgt := (by simpa using hj : f j≠0 ∧ e<j).2
    rw [Finsupp.mem_support_single] at hk
    exact hk.1 ▸ jgt.le
  · intro j hj k hk
    have klt := (by simpa using hk : f k≠0 ∧ k<e).2
    rcases Finset.mem_union.mp (Finsupp.support_add hj) with q|q
    · exact klt.le.trans (by simpa using q : f j≠0 ∧ e<j).2.le
    · rw [Finsupp.mem_support_single] at q
      exact q.1 ▸ klt.le

/-- At a highest differing coordinate, lower terms cannot consume one
unit of the corresponding place value. -/
theorem eval_lt_of_highDiff {b : Ordinal.{0}} (hb : 0<b)
    {f g : Ordinal.{0}→₀ Ordinal.{0}} (hf : ∀ j, f j<b) (e : Ordinal.{0})
    (high : ∀ j, e<j → f j=g j) (d : f e<g e) :
    CNF.eval b f<CNF.eval b g := by
  classical
  have same : f.filter (fun j=>e<j) = g.filter (fun j=>e<j) := by
    ext j
    by_cases hj : e<j <;> simp [hj,high j]
  rw [evalSplit b f e,evalSplit b g e,same]
  have low : CNF.eval b (f.filter (fun j=>j<e))<b^e :=
    CNF.eval_lt (by intro j; by_cases hj:j<e <;> simp [hj,hf j,hb])
      (by intro j hj; exact (by simpa using hj : f j≠0 ∧ j<e).2)
  have step : b^e*f e + CNF.eval b (f.filter (fun j=>j<e)) < b^e*g e := by
    calc
      _ < b^e*f e+b^e := add_lt_add_right low _
      _ = b^e*(f e+1) := by rw [mul_add,mul_one]
      _ ≤ b^e*g e := mul_le_mul_right (by rwa [←Order.succ_eq_add_one,Order.succ_le_iff]) _
  have bound := step.trans_le (le_self_add : b^e*g e ≤ b^e*g e + CNF.eval b (g.filter (fun j=>j<e)))
  rw [add_assoc,add_assoc]
  exact add_lt_add_right bound _

/-- Finite vectors indexed by finite ordinal exponents, with finite
ordinal coefficients. This is the exact abstract CNF domain. -/
def FiniteVector := {f : Ordinal.{0}→₀ Ordinal.{0} //
  (∀ j, f j<omega0) ∧ (∀ j∈f.support,j<omega0)}

def vecLess (f g : FiniteVector) : Prop :=
  ∃ j, (∀ k, j<k → f.val k=g.val k) ∧ f.val j<g.val j

def value (f : FiniteVector) : Ordinal.{0} := CNF.eval omega0 f.val

theorem value_lt (f : FiniteVector) : value f<omega0^omega0 :=
  CNF.eval_lt f.property.1 f.property.2

theorem value_inj : Function.Injective value := by
  intro f g h
  apply Subtype.ext
  have h' := congrArg (CNF.coeff omega0) h
  simpa only [value,CNF.coeff_eval one_lt_omega0 f.property.1,
    CNF.coeff_eval one_lt_omega0 g.property.1] using h'

theorem value_surj (a : Ordinal.{0}) (ha : a<omega0^omega0) : ∃ f : FiniteVector,value f=a := by
  let f := CNF.coeff omega0 a
  have bounded : ∀ j, f j<omega0 := by
    intro j
    by_cases h : j ∈ (CNF omega0 a).map Prod.fst
    · obtain ⟨⟨e,c⟩,hc,eq⟩ := List.mem_map.mp h
      change e=j at eq
      subst e
      exact (CNF.coeff_of_mem_CNF hc) ▸ CNF.snd_lt one_lt_omega0 hc
    · rw [CNF.coeff_of_notMem_CNF h]
      exact omega0_pos
  have finite : ∀ j∈f.support,j<omega0 := by
    intro j hj
    by_contra hn
    have h := CNF.coeff_eq_zero_of_lt (ha.trans_le (opow_le_opow_right omega0_pos (le_of_not_gt hn)))
    exact (Finsupp.mem_support_iff.mp hj) h
  exact ⟨⟨f,bounded,finite⟩,CNF.eval_coeff _ _⟩

theorem vecLess_iff (f g : FiniteVector) : vecLess f g ↔ value f<value g := by
  constructor
  · rintro ⟨j,h,lt⟩
    exact eval_lt_of_highDiff omega0_pos f.property.1 j h lt
  · intro h
    classical
    let s := (f.val.support ∪ g.val.support).filter (fun j=>f.val j≠g.val j)
    have ne : s.Nonempty := by
      by_contra! empty
      have eq : f.val=g.val := by
        ext j
        by_contra! diff
        have mem : j ∈ f.val.support ∪ g.val.support := by
          by_contra hn
          simp at hn
          exact diff (hn.1.trans hn.2.symm)
        have q : j∈s := Finset.mem_filter.mpr ⟨mem,diff⟩
        rw [empty] at q
        exact Finset.notMem_empty _ q
      exact h.ne (congrArg (CNF.eval omega0) eq)
    let e := s.max' ne
    have ediff := (Finset.mem_filter.mp (s.max'_mem ne)).2
    have high : ∀ j,e<j → f.val j=g.val j := by
      intro j hj
      by_contra! diff
      have mem : j∈f.val.support ∪ g.val.support := by
        by_contra hn
        simp at hn
        exact diff (hn.1.trans hn.2.symm)
      exact (not_lt_of_ge (s.le_max' j (Finset.mem_filter.mpr ⟨mem,diff⟩))) hj
    rcases lt_or_gt_of_ne ediff with lt|gt
    · exact ⟨e,high,lt⟩
    · exact False.elim (h.not_gt (eval_lt_of_highDiff omega0_pos g.property.1 e (fun j hj=>(high j hj).symm) gt))

def vectorIso : vecLess ≃r ((· < ·) : Set.Iio (omega0^omega0 : Ordinal.{0})→Set.Iio (omega0^omega0 : Ordinal.{0})→Prop) := by
  refine ⟨Equiv.ofBijective (fun f=>⟨value f,value_lt f⟩) ⟨?_,?_⟩,?_⟩
  · exact fun f g h=>value_inj (congrArg Subtype.val h)
  · intro a
    obtain ⟨f,e⟩ := value_surj a.val a.property
    exact ⟨f,Subtype.ext e⟩
  · intro f g
    change value f<value g ↔ vecLess f g
    exact (vecLess_iff f g).symm

#print axioms vectorIso
end
end OrdinalAnalysisMathlib.VectorOrdinal

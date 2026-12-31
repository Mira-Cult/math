import PAAnalysis.Ordinal
import PAAnalysis.OrdinalCutoffs
import Mathlib.SetTheory.Ordinal.Veblen

/-! Ordinary ordinal denotation of the actual repeated-summand PAAnalysis CNF. -/
set_option autoImplicit false
namespace BeeperPA.Ordinal.RawE0
open _root_.Ordinal
open scoped _root_.Ordinal
noncomputable def value : RawE0 → Ordinal.{0}
  | .zero => 0
  | .cons e r => ω ^ value e + value r

def Ordered : RawE0 → Prop
  | .zero => True
  | .cons e .zero => Ordered e
  | .cons e (.cons f r) => Ordered e ∧ Ordered (.cons f r) ∧ value f ≤ value e

theorem ordered_parts {e r : RawE0} (h : Ordered (.cons e r)) :
    Ordered e ∧ Ordered r := by
  cases r with
  | zero => exact ⟨h, trivial⟩
  | cons f r => exact ⟨h.1,h.2.1⟩

theorem value_pos (e r : RawE0) : 0 < value (.cons e r) := by
  change 0 < ω ^ value e + value r
  exact (opow_pos _ omega0_pos).trans_le le_self_add

theorem head_lower (e r : RawE0) : ω ^ value e ≤ value (.cons e r) :=
  le_self_add

theorem head_upper (e r : RawE0) (h : Ordered (.cons e r)) :
    value (.cons e r) < ω ^ (value e + 1) := by
  apply isPrincipal_add_omega0_opow _
  · exact (opow_lt_opow_iff_right one_lt_omega0).2 (lt_add_one _)
  · cases r with
    | zero => exact opow_pos _ omega0_pos
    | cons f r =>
      exact (head_upper f r h.2.1).trans_le ((opow_le_opow_iff_right one_lt_omega0).2 (add_le_add_left h.2.2 _))
termination_by sizeOf r

theorem compare_value (a b : RawE0) (ha : a.Ordered) (hb : b.Ordered) :
    (a.ltb b = true ↔ a.value < b.value) ∧ (a.value = b.value → a = b) := by
  cases a with
  | zero =>
    cases b with
    | zero => simp [ltb,value]
    | cons f s => exact ⟨by exact iff_of_true rfl (value_pos f s),fun h => False.elim ((ne_of_gt (value_pos f s)) h.symm)⟩
  | cons e r =>
    cases b with
    | zero =>
      exact ⟨by simp [ltb,value,not_lt_zero],fun h => False.elim ((ne_of_gt (value_pos e r)) h)⟩
    | cons f s =>
      have he := compare_value e f (ordered_parts ha).1 (ordered_parts hb).1
      have hr := compare_value r s (ordered_parts ha).2 (ordered_parts hb).2
      by_cases h : e = f
      · subst f
        constructor
        · simpa [ltb,value] using hr.1
        · intro h
          exact congrArg (RawE0.cons e) (hr.2 (add_left_cancel h))
      · have hne : value e ≠ value f := fun hv => h (he.2 hv)
        have upper : ∀ (x y u v : RawE0), Ordered (.cons x u) →
            value x < value y → value (.cons x u) < value (.cons y v) := by
          intro x y u v hx hxy
          exact (head_upper x u hx).trans_le
            (((opow_le_opow_iff_right one_lt_omega0).2 (show value x + 1 ≤ value y from Order.succ_le_of_lt hxy)).trans (head_lower y v))
        rcases lt_or_gt_of_ne hne with hlt|hgt
        · have h' := upper e f r s ha hlt
          simp [ltb,beq_false_of_ne h,he.1,hlt,h',ne_of_lt h']
        · have h' := upper f e s r hb hgt
          simp [ltb,beq_false_of_ne h,he.1,not_lt_of_gt hgt,not_lt_of_gt h',ne_of_gt h']
termination_by sizeOf a + sizeOf b

theorem ordered_of_cnf (a : RawE0) (h : a.isCNF=true) : Ordered a := by
  cases a with
  | zero => trivial
  | cons e r =>
    have hp := E0.isCNF_tail h
    have he := ordered_of_cnf e hp.1
    have hr := ordered_of_cnf r hp.2
    cases r with
    | zero => exact he
    | cons f s =>
      simp only [isCNF,Bool.and_eq_true,Bool.not_eq_true'] at h
      refine ⟨he,hr,le_of_not_gt ?_⟩
      intro hlt
      have := (compare_value e f he (ordered_parts hr).1).1.mpr hlt
      rw [h.1.1] at this
      contradiction

theorem compare_cnf (a b : RawE0) (ha : a.isCNF=true) (hb : b.isCNF=true) :
    a.ltb b=true ↔ a.value < b.value :=
  (compare_value a b (ordered_of_cnf a ha) (ordered_of_cnf b hb)).1

theorem value_injective (a b : RawE0) (ha : a.isCNF=true) (hb : b.isCNF=true) :
    a.value=b.value → a=b :=
  (compare_value a b (ordered_of_cnf a ha) (ordered_of_cnf b hb)).2

theorem value_lt_epsilon (a : RawE0) : a.value < ε₀ := by
  induction a with
  | zero => exact epsilon_pos _
  | cons e r he hr =>
    change ω ^ value e + value r < ε₀
    have hpow := (opow_lt_opow_iff_right one_lt_omega0).2 he
    rw [omega0_opow_epsilon] at hpow
    have hp : IsPrincipal (· + ·) (ε₀ : Ordinal.{0}) := by
      rw [←omega0_opow_epsilon 0]
      exact isPrincipal_add_omega0_opow _
    exact hp hpow hr

theorem complete (o : Ordinal.{0}) (ho : o < ε₀) :
    ∃ a : RawE0, a.isCNF=true ∧ a.value=o := by
  induction o using (WellFounded.induction (wellFounded_lt : WellFounded (fun a b : Ordinal.{0} => a < b))) with
  | h o ih =>
    by_cases hz : o=0
    · exact ⟨.zero,rfl,hz.symm⟩
    let e := log ω o
    have hpow : ω ^ e ≤ o := opow_log_le_self _ hz
    have he : e < o := by
      apply lt_of_le_of_ne (log_le_self _ _)
      intro heq
      have hh : ω ^ o ≤ o := heq ▸ hpow
      exact (not_le_of_gt ho) (epsilon_zero_le_of_omega0_opow_le hh)
    let r := o - ω ^ e
    have hr : r < o := sub_omega0_opow_log_lt hz
    obtain ⟨a,ha,hae⟩ := ih e he (he.trans ho)
    obtain ⟨b,hb,hbr⟩ := ih r hr (hr.trans ho)
    refine ⟨.cons a b,?_,?_⟩
    · cases b with
      | zero => exact ha
      | cons f s =>
        have hf := (E0.isCNF_tail hb).1
        have hfv : f.value ≤ e := by
          apply (opow_le_iff_le_log one_lt_omega0 hz).1
          exact (head_lower f s).trans (hbr.le.trans hr.le)
        have hn : a.ltb f=false := by
          cases hx : a.ltb f
          · rfl
          · have := (compare_cnf a f ha hf).1 hx
            rw [hae] at this
            exact False.elim ((not_lt_of_ge hfv) this)
        simp only [isCNF,Bool.and_eq_true,Bool.not_eq_true']
        exact ⟨⟨hn,ha⟩,hb⟩
    · change ω ^ a.value + b.value=o
      rw [hae,hbr]
      exact Ordinal.add_sub_cancel_of_le hpow

theorem rawAdd_value (a b : RawE0) (ha : a.isCNF=true) (hb : b.isCNF=true) :
    (E0.rawAdd a b).value = a.value+b.value := by
  cases a with
  | zero => simp [E0.rawAdd,value]
  | cons e r =>
    cases b with
    | zero => simp [E0.rawAdd,value]
    | cons f s =>
      simp only [E0.rawAdd]
      split
      · rename_i hlt
        have h : value (.cons e r) < ω ^ value f :=
          (head_upper e r (ordered_of_cnf _ ha)).trans_le
            ((opow_le_opow_iff_right one_lt_omega0).2
              (show value e+1 ≤ value f from Order.succ_le_of_lt
                ((compare_cnf e f (E0.isCNF_tail ha).1 (E0.isCNF_tail hb).1).1 hlt)))
        exact ((isPrincipal_add_omega0_opow _).add_eq_right_of_le h (head_lower f s)).symm
      · change ω ^ e.value + (E0.rawAdd r (.cons f s)).value = _
        rw [rawAdd_value r (.cons f s) (E0.isCNF_tail ha).2 hb]
        exact (add_assoc _ _ _).symm

#print axioms compare_cnf
#print axioms value_injective
#print axioms value_lt_epsilon
#print axioms complete
#print axioms rawAdd_value
end BeeperPA.Ordinal.RawE0

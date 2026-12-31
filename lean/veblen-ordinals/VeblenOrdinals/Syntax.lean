import Mathlib.SetTheory.Ordinal.Veblen
import Mathlib.SetTheory.Ordinal.CantorNormalForm

/-! Intrinsic finite Veblen expressions. The constructors and comparison
are independent of any calculus, proof enumeration or ordinal clock. -/
set_option autoImplicit false
namespace VeblenNotation
open Ordinal
open scoped Ordinal

inductive Raw where
  | zero
  | add (index argument tail : Raw)
  deriving DecidableEq, Repr

noncomputable def Raw.value : Raw → Ordinal.{0}
  | .zero => 0
  | .add a b t => veblen a.value b.value + t.value

noncomputable def Raw.head : Raw → Ordinal.{0}
  | .zero => 0
  | .add a b _ => veblen a.value b.value

theorem Raw.size_positive (x : Raw) : 0 < sizeOf x := by cases x <;> simp

/-- Comparisons of successive Veblen principal terms, with the remaining
    normal-form sum compared only when their heads agree. -/
def Raw.compare : (x y : Raw) → Ordering
  | .zero, .zero => .eq
  | .zero, .add .. => .lt
  | .add .., .zero => .gt
  | .add a b t, .add c d u =>
    let h :=
      match compare a c with
      | .eq => compare b d
      | .lt => compare b (.add c d .zero)
      | .gt => compare (.add a b .zero) d
    match h with
    | .eq => compare t u
    | .lt => .lt
    | .gt => .gt
termination_by x y => sizeOf x + sizeOf y
decreasing_by
  all_goals simp_wf
  all_goals first | omega | have := Raw.size_positive a; have := Raw.size_positive c; omega

/-- Ordered sums, allowing redundant fixed-point names temporarily.
    This lets the decision algorithm compare a candidate principal term
    before checking its normalization condition. -/
def Raw.Ordered : Raw → Prop
  | .zero => True
  | .add a b t =>
      a.Ordered ∧ b.Ordered ∧ t.Ordered ∧
      t.head ≤ veblen a.value b.value

/-- Independent semantic normal form: principal summands are nonincreasing,
    and a Veblen argument is strictly below its own principal term.
    The latter prevents redundant fixed-point names. -/
def Raw.Normal : Raw → Prop
  | .zero => True
  | .add a b t =>
      a.Normal ∧ b.Normal ∧ t.Normal ∧
      b.value < veblen a.value b.value ∧
      t.head ≤ veblen a.value b.value

theorem Raw.normal_ordered {x : Raw} (h : x.Normal) : x.Ordered := by
  induction x with
  | zero => trivial
  | add a b t ha hb ht =>
    rcases h with ⟨hA,hB,hT,_,hHead⟩
    exact ⟨ha hA,hb hB,ht hT,hHead⟩

theorem principal (a b : Ordinal.{0}) :
    IsPrincipal (· + ·) (veblen a b) := by
  obtain ⟨v,h⟩ := veblen_mem_range_opow a b
  rw [← h]
  exact isPrincipal_add_omega0_opow v

theorem gammaPrincipal : IsPrincipal (· + ·) (Γ₀ : Ordinal.{0}) := by
  rw [← veblen_gamma_zero 0]
  exact principal _ _

theorem gammaClosed {a b : Ordinal.{0}} (ha : a < Γ₀) (hb : b < Γ₀) :
    veblen a b < Γ₀ := by
  have he : veblen a Γ₀ = Γ₀ := by
    rw [← veblen_gamma_zero 0, veblen_veblen_of_lt ha]
  rw [← he]
  exact (veblen_right_strictMono a) hb

theorem Raw.value_lt_gamma (t : Raw) : t.value < Γ₀ := by
  induction t with
  | zero => exact (gamma_ne_zero).bot_lt
  | add a b t ha hb ht =>
    exact gammaPrincipal (gammaClosed ha hb) ht

theorem Raw.value_pos (a b t : Raw) : 0 < Raw.value (.add a b t) := by
  change 0 < veblen a.value b.value + t.value
  exact (veblen_pos).trans_le le_self_add

theorem Raw.headBound {t : Raw} (hn : t.Ordered) {q : Ordinal.{0}}
    (hp : IsPrincipal (· + ·) q) (h : t.head < q) : t.value < q := by
  induction t with
  | zero => exact h
  | add a b t _ _ ih =>
    rcases hn with ⟨_,_,hnt,hle⟩
    exact hp h (ih hnt (hle.trans_lt h))

theorem Raw.principalOrdered {a b t : Raw} (h : (Raw.add a b t).Ordered) :
    (Raw.add a b .zero).Ordered := by
  rcases h with ⟨ha,hb,_,_⟩
  exact ⟨ha,hb,True.intro,zero_le⟩

theorem cmp_add_same (p a b : Ordinal.{0}) : cmp (p+a) (p+b) = cmp a b := by
  rcases lt_trichotomy a b with h|rfl|h
  · rw [(cmp_eq_lt_iff _ _).mpr (add_lt_add_right h p), (cmp_eq_lt_iff _ _).mpr h]
  · rw [(cmp_eq_eq_iff _ _).mpr rfl, (cmp_eq_eq_iff _ _).mpr rfl]
  · rw [(cmp_eq_gt_iff _ _).mpr (add_lt_add_right h p), (cmp_eq_gt_iff _ _).mpr h]

theorem Raw.compare_exact : (x y : Raw) → x.Ordered → y.Ordered →
    x.compare y = cmp x.value y.value
  | .zero, .zero, _, _ => by
    rw [Raw.compare, Raw.value]
    exact ((cmp_eq_eq_iff (0 : Ordinal.{0}) 0).mpr rfl).symm
  | .zero, .add c d u, _, _ => by
    rw [Raw.compare, Raw.value]
    exact ((cmp_eq_lt_iff _ _).mpr (Raw.value_pos c d u)).symm
  | .add a b t, .zero, _, _ => by
    rw [Raw.compare, Raw.value]
    exact ((cmp_eq_gt_iff _ _).mpr (Raw.value_pos a b t)).symm
  | .add a b t, .add c d u, hx, hy => by
      have ha := hx.1
      have hb := hx.2.1
      have ht := hx.2.2.1
      have hc := hy.1
      have hd := hy.2.1
      have hu := hy.2.2.1
      have hhead :
          (match a.compare c with
           | .eq => b.compare d
           | .lt => b.compare (Raw.add c d Raw.zero)
           | .gt => (Raw.add a b Raw.zero).compare d) =
          cmp (veblen a.value b.value) (veblen c.value d.value) := by
        rw [Ordinal.cmp_veblen, ← Raw.compare_exact a c ha hc]
        cases h : a.compare c with
        | eq => exact Raw.compare_exact b d hb hd
        | lt =>
          have e := Raw.compare_exact b (Raw.add c d .zero) hb (Raw.principalOrdered hy)
          simpa [Raw.value] using e
        | gt =>
          have e := Raw.compare_exact (Raw.add a b .zero) d (Raw.principalOrdered hx) hd
          simpa [Raw.value] using e
      rw [Raw.compare, hhead]
      cases h : cmp (veblen a.value b.value) (veblen c.value d.value) with
      | eq =>
        have he := (cmp_eq_eq_iff _ _).mp h
        change t.compare u =
          cmp (veblen a.value b.value + t.value) (veblen c.value d.value + u.value)
        rw [he, cmp_add_same]
        exact Raw.compare_exact t u ht hu
      | lt =>
        have hl := (cmp_eq_lt_iff _ _).mp h
        have hl' := Raw.headBound hx (principal c.value d.value) hl
        exact ((cmp_eq_lt_iff _ _).mpr (hl'.trans_le le_self_add)).symm
      | gt =>
        have hl := (cmp_eq_gt_iff _ _).mp h
        have hl' := Raw.headBound hy (principal a.value b.value) hl
        exact ((cmp_eq_gt_iff _ _).mpr (hl'.trans_le le_self_add)).symm
termination_by x y => sizeOf x + sizeOf y
decreasing_by
  all_goals simp_wf
  all_goals first | omega | have := Raw.size_positive a; have := Raw.size_positive c; omega

def Raw.onlyHead : Raw → Raw
  | .zero => .zero
  | .add a b _ => .add a b .zero

theorem Raw.onlyHead_value (x : Raw) : x.onlyHead.value = x.head := by
  cases x <;> simp [Raw.onlyHead,Raw.value,Raw.head]

theorem Raw.onlyHead_ordered {x : Raw} (h : x.Ordered) : x.onlyHead.Ordered := by
  cases x with
  | zero => trivial
  | add a b t => exact Raw.principalOrdered h

/-- The executable legality test for the independent semantic normal form. -/
def Raw.normalCheck : Raw → Bool
  | .zero => true
  | .add a b t =>
    a.normalCheck && b.normalCheck && t.normalCheck &&
      (b.compare (.add a b .zero) == .lt) &&
      !(t.onlyHead.compare (.add a b .zero) == .gt)

theorem Raw.normalCheck_exact (x : Raw) : x.normalCheck = true ↔ x.Normal := by
  induction x with
  | zero => simp [Raw.normalCheck,Raw.Normal]
  | add a b t ia ib it =>
    simp only [Raw.normalCheck,Raw.Normal,Bool.and_eq_true,ia,ib,it,beq_iff_eq,
      Bool.not_eq_true']
    constructor
    · rintro ⟨⟨⟨⟨ha,hb⟩,ht⟩,harg⟩,hhead⟩
      have hp : (Raw.add a b .zero).Ordered :=
        ⟨Raw.normal_ordered ha,Raw.normal_ordered hb,True.intro,zero_le⟩
      rw [Raw.compare_exact b _ (Raw.normal_ordered hb) hp] at harg
      have harg' := (cmp_eq_lt_iff _ _).mp harg
      rw [Raw.compare_exact _ _ (Raw.onlyHead_ordered (Raw.normal_ordered ht)) hp,
        Raw.onlyHead_value] at hhead
      have hhead' : t.head ≤ veblen a.value b.value := by
        apply le_of_not_gt
        intro h
        have e := (cmp_eq_gt_iff t.head (Raw.add a b .zero).value).mpr (by simpa [Raw.value] using h)
        rw [e] at hhead
        contradiction
      exact ⟨ha,hb,ht,by simpa [Raw.value] using harg',hhead'⟩
    · rintro ⟨ha,hb,ht,harg,hhead⟩
      have hp : (Raw.add a b .zero).Ordered :=
        ⟨Raw.normal_ordered ha,Raw.normal_ordered hb,True.intro,zero_le⟩
      refine ⟨⟨⟨⟨ha,hb⟩,ht⟩,?_⟩,?_⟩
      · rw [Raw.compare_exact b _ (Raw.normal_ordered hb) hp]
        exact (cmp_eq_lt_iff _ _).mpr (by simpa [Raw.value] using harg)
      · rw [Raw.compare_exact _ _ (Raw.onlyHead_ordered (Raw.normal_ordered ht)) hp,
          Raw.onlyHead_value]
        apply beq_false_of_ne
        intro h
        have h' := (cmp_eq_gt_iff _ _).mp h
        exact (not_lt_of_ge hhead) (by simpa [Raw.value] using h')

/-- Canonical Veblen codes are uniquely determined by their values. -/
theorem Raw.value_injective : (x y : Raw) → x.Normal → y.Normal →
    x.value = y.value → x = y
  | .zero, .zero, _, _, _ => rfl
  | .zero, .add c d u, _, _, h => by
    exact False.elim ((ne_of_gt (Raw.value_pos c d u)) h.symm)
  | .add a b t, .zero, _, _, h => by
    exact False.elim ((ne_of_gt (Raw.value_pos a b t)) h)
  | .add a b t, .add c d u, hx, hy, h => by
    have hpq : veblen a.value b.value = veblen c.value d.value := by
      rcases lt_trichotomy (veblen a.value b.value) (veblen c.value d.value) with hl|he|hg
      · have hh := Raw.headBound (Raw.normal_ordered hx) (principal c.value d.value) hl
        have hs : (Raw.add a b t).value < (Raw.add c d u).value :=
          hh.trans_le le_self_add
        exact False.elim ((ne_of_lt hs) h)
      · exact he
      · have hh := Raw.headBound (Raw.normal_ordered hy) (principal a.value b.value) hg
        have hs : (Raw.add c d u).value < (Raw.add a b t).value :=
          hh.trans_le le_self_add
        exact False.elim ((ne_of_lt hs) h.symm)
    have htail : t.value = u.value := by
      have he : veblen a.value b.value + t.value =
          veblen a.value b.value + u.value := by
        simpa only [Raw.value,← hpq] using h
      have e := congrArg (fun z : Ordinal.{0} => z - veblen a.value b.value) he
      simpa only [Ordinal.add_sub_cancel] using e
    rcases veblen_eq_veblen_iff.mp hpq with ⟨h1,h2⟩|⟨_,h2⟩|⟨_,h2⟩
    · have ea := Raw.value_injective a c hx.1 hy.1 h1
      have eb := Raw.value_injective b d hx.2.1 hy.2.1 h2
      have et := Raw.value_injective t u hx.2.2.1 hy.2.2.1 htail
      rw [ea,eb,et]
    · exact False.elim ((ne_of_lt hx.2.2.2.1) (h2.trans hpq.symm))
    · exact False.elim ((ne_of_lt hy.2.2.2.1) (h2.symm.trans hpq))
termination_by x y => sizeOf x + sizeOf y
decreasing_by all_goals (simp_wf; omega)

theorem Raw.head_le_value (t : Raw) : t.head ≤ t.value := by
  cases t with
  | zero => exact le_rfl
  | add a b r => exact le_self_add

/-- The leading summand of a code below a nonzero ordinal lies below or
    equals that ordinal's leading Cantor principal. -/
theorem Raw.head_le_leading (t : Raw) {a : Ordinal.{0}} (ha : a ≠ 0)
    (h : t.value ≤ a) : t.head ≤ ω ^ log ω a := by
  cases t with
  | zero => exact zero_le
  | add x y t =>
    obtain ⟨e,he⟩ := veblen_mem_range_opow x.value y.value
    change (ω : Ordinal.{0}) ^ e = veblen x.value y.value at he
    change veblen x.value y.value ≤ ω ^ log ω a
    rw [← he]
    have hpow : (ω : Ordinal.{0}) ^ e ≤ a := by
      rw [he]
      exact (Raw.head_le_value (.add x y t)).trans h
    exact opow_le_opow_right omega0_pos ((opow_le_iff_le_log one_lt_omega0 ha).mp hpow)

/-- Every ordinary ordinal strictly below Gamma-zero has a canonical
    finite Veblen expression. This uses the actual inverse Veblen
    functions for each leading Cantor principal, not a cofinal subsequence. -/
theorem Raw.complete : ∀ a : Ordinal.{0}, a < Γ₀ →
    ∃ t : Raw, t.Normal ∧ t.value = a := by
  intro a
  induction a using WellFoundedLT.induction with
  | ind a ih =>
    intro ha
    by_cases ha0 : a = 0
    · exact ⟨.zero,True.intro,ha0.symm⟩
    let e := log ω a
    let p := (ω : Ordinal.{0}) ^ e
    let i := invVeblen₁ e
    let b := invVeblen₂ e
    let r := a - p
    have hp : p ≤ a := opow_log_le_self ω ha0
    have hpg : p < Γ₀ := hp.trans_lt ha
    have hpr : veblen i b = p := veblen_invVeblen₁_invVeblen₂ e
    have hip : i ≤ p := hpr ▸ left_le_veblen i b
    have hi : i < p := by
      by_contra! h
      have hveb : veblen i 0 ≤ i := by
        have hv := (veblen_right_strictMono i).monotone (show 0 ≤ b from zero_le)
        rw [hpr] at hv
        exact hv.trans h
      exact (not_le_of_gt (hip.trans_lt hpg)) (gamma_zero_le_of_veblen_le hveb)
    have hb : b < p := invVeblen₂_lt e
    have hr : r < a := sub_omega0_opow_log_lt ha0
    obtain ⟨ti,hNi,hVi⟩ := ih i (hi.trans_le hp) (hi.trans hpg)
    obtain ⟨tb,hNb,hVb⟩ := ih b (hb.trans_le hp) (hb.trans hpg)
    obtain ⟨tr,hNr,hVr⟩ := ih r hr (hr.trans ha)
    have hHead : tr.head ≤ p := by
      exact Raw.head_le_leading tr ha0 (by rw [hVr]; exact hr.le)
    refine ⟨.add ti tb tr,?_,?_⟩
    · refine ⟨hNi,hNb,hNr,?_,?_⟩
      · rw [hVi,hVb,hpr]
        exact hb
      · rw [hVi,hVb,hpr]
        exact hHead
    · rw [Raw.value,hVi,hVb,hVr,hpr]
      exact Ordinal.add_sub_cancel_of_le hp

/-- Smart principal constructor, removing exactly the redundant
    fixed-point case. This is an actual symbolic Veblen operation. -/
def Raw.applyVeblen (a b : Raw) : Raw :=
  if b.compare (.add a b .zero) == .eq then b else .add a b .zero

theorem Raw.applyVeblen_exact {a b : Raw} (ha : a.Normal) (hb : b.Normal) :
    (a.applyVeblen b).Normal ∧
      (a.applyVeblen b).value = veblen a.value b.value := by
  have hp : (Raw.add a b .zero).Ordered :=
    ⟨Raw.normal_ordered ha, Raw.normal_ordered hb, True.intro, zero_le⟩
  have hcomp := Raw.compare_exact b (.add a b .zero) (Raw.normal_ordered hb) hp
  have hl : b.value ≤ veblen a.value b.value := right_le_veblen _ _
  unfold Raw.applyVeblen
  by_cases eq : b.compare (.add a b .zero) == .eq
  · simp only [eq]
    have he : b.compare (.add a b .zero) = .eq := beq_iff_eq.mp eq
    rw [hcomp] at he
    have hv := (cmp_eq_eq_iff _ _).mp he
    exact ⟨hb, by simpa [Raw.value] using hv⟩
  · simp only [eq]
    have hn : b.value ≠ veblen a.value b.value := by
      intro h
      apply eq
      apply beq_iff_eq.mpr
      rw [hcomp]
      apply (cmp_eq_eq_iff _ _).mpr
      simpa [Raw.value] using h
    exact ⟨⟨ha,hb,True.intro, lt_of_le_of_ne hl hn,zero_le⟩,by simp [Raw.value]⟩

/-- Ordinal addition in Veblen normal form, dropping the left summands
    absorbed by the leading principal of the right operand. -/
def Raw.plus : Raw → Raw → Raw
  | .zero, b => b
  | a, .zero => a
  | .add a b t, .add c d u =>
      if (Raw.add a b .zero).compare (.add c d .zero) == .lt
      then .add c d u
      else .add a b (t.plus (.add c d u))

theorem Raw.plus_head (x y : Raw) :
    (x.plus y).head = x.head ∨ (x.plus y).head = y.head := by
  cases x with
  | zero => exact Or.inr rfl
  | add a b t =>
    cases y with
    | zero => exact Or.inl rfl
    | add c d u =>
      rw [Raw.plus]
      split <;> first | exact Or.inr rfl | exact Or.inl rfl

theorem Raw.plus_exact : (a b : Raw) → a.Normal → b.Normal →
    (a.plus b).Normal ∧ (a.plus b).value = a.value + b.value
  | .zero, b, _, hb => by
    exact ⟨hb, by simp [Raw.plus,Raw.value]⟩
  | .add a b t, .zero, ha, _ => by
    exact ⟨ha, by simp [Raw.plus,Raw.value]⟩
  | .add a b t, .add c d u, hx, hy => by
    have hOa := Raw.principalOrdered (Raw.normal_ordered hx)
    have hOb := Raw.principalOrdered (Raw.normal_ordered hy)
    have hcomp := Raw.compare_exact (Raw.add a b .zero) (Raw.add c d .zero) hOa hOb
    rw [Raw.plus]
    by_cases hl : (Raw.add a b .zero).compare (.add c d .zero) == .lt
    · simp [hl]
      refine ⟨hy,?_⟩
      have e : (Raw.add a b .zero).compare (.add c d .zero) = .lt := beq_iff_eq.mp hl
      rw [hcomp] at e
      have hp : veblen a.value b.value < veblen c.value d.value :=
        by simpa [Raw.value] using (cmp_eq_lt_iff _ _).mp e
      have hlt := Raw.headBound (Raw.normal_ordered hx) (principal c.value d.value) hp
      have hsum := (principal c.value d.value).add_eq_right hlt
      change veblen c.value d.value + u.value =
        (Raw.add a b t).value + (veblen c.value d.value + u.value)
      rw [← add_assoc, hsum]
    · simp [hl]
      have hp : veblen c.value d.value ≤ veblen a.value b.value := by
        apply le_of_not_gt
        intro e
        apply hl
        apply beq_iff_eq.mpr
        rw [hcomp]
        exact (cmp_eq_lt_iff _ _).mpr (by simpa [Raw.value] using e)
      have hr := Raw.plus_exact t (.add c d u) hx.2.2.1 hy
      refine ⟨⟨hx.1,hx.2.1,hr.1,hx.2.2.2.1,?_⟩,?_⟩
      · rcases Raw.plus_head t (.add c d u) with h|h
        · rw [h]
          exact hx.2.2.2.2
        · rw [h]
          exact hp
      · rw [Raw.value,hr.2,Raw.value]
        exact (add_assoc _ _ _).symm

#print axioms Raw.compare
#print axioms Raw.value_lt_gamma
#print axioms Raw.headBound
#print axioms Raw.compare_exact
#print axioms Raw.normalCheck_exact
#print axioms Raw.value_injective
#print axioms Raw.complete
#print axioms Raw.applyVeblen_exact
#print axioms Raw.plus_exact
end VeblenNotation

import BeeperPA.Ordinal

/-!
# Extra Ordinal, Fundamental Sequence, Norm, and Hardy/FGH Lemmas (`< ε₀`)

Implements Appendix A (`(F1)`–`(F6)`, Lemmas A.2–A.11) of Kapila (`hexagon:2611.00281v1`)
plus `ω · k` and `ω² · α` helpers on top of `BeeperPA.Ordinal.E0` without modifying
`BeeperPA/Ordinal.lean`.
-/

set_option autoImplicit false

namespace BeeperPA.Worm.OrdinalExtra

open BeeperPA.Ordinal
open BeeperPA.Ordinal.E0

/-! ## 1. Basic Order and `RawE0` Structural Lemmas -/

theorem le_refl (a : E0) : a ≤ a := by
  rw [le_iff_lt_or_eq]; exact .inr rfl

theorem le_of_lt {a b : E0} (h : a < b) : a ≤ b := by
  rw [le_iff_lt_or_eq]; exact .inl h

theorem ne_of_lt {a b : E0} (h : a < b) : a ≠ b := by
  intro heq; subst heq; exact lt_irrefl a h

theorem ne_of_gt {a b : E0} (h : b < a) : a ≠ b :=
  Ne.symm (ne_of_lt h)

theorem lt_of_lt_of_le {a b c : E0} (h1 : a < b) (h2 : b ≤ c) : a < c := by
  rcases le_iff_lt_or_eq.mp h2 with hbc | rfl
  · exact lt_trans h1 hbc
  · exact h1

theorem lt_of_le_of_lt {a b c : E0} (h1 : a ≤ b) (h2 : b < c) : a < c := by
  rcases le_iff_lt_or_eq.mp h1 with hab | rfl
  · exact lt_trans hab h2
  · exact h2

theorem le_trans {a b c : E0} (h1 : a ≤ b) (h2 : b ≤ c) : a ≤ c := by
  rcases le_iff_lt_or_eq.mp h1 with hab | rfl
  · exact le_of_lt (lt_of_lt_of_le hab h2)
  · exact h2

theorem le_antisymm {a b : E0} (h1 : a ≤ b) (h2 : b ≤ a) : a = b := by
  rcases le_iff_lt_or_eq.mp h1 with hab | rfl
  · rcases le_iff_lt_or_eq.mp h2 with hba | rfl
    · exact absurd hba (lt_asymm hab)
    · rfl
  · rfl

theorem not_lt_iff_le {a b : E0} : ¬ (a < b) ↔ b ≤ a := by
  change ¬ (RawE0.ltb a.val b.val = true) ↔ RawE0.ltb a.val b.val = false
  cases RawE0.ltb a.val b.val <;> simp

theorem not_le_iff_lt {a b : E0} : ¬ (a ≤ b) ↔ b < a := by
  change ¬ (RawE0.ltb b.val a.val = false) ↔ RawE0.ltb b.val a.val = true
  cases RawE0.ltb b.val a.val <;> simp

theorem le_total (a b : E0) : a ≤ b ∨ b ≤ a := by
  rcases lt_trichotomy a b with h | rfl | h
  · exact .inl (le_of_lt h)
  · exact .inl (le_refl a)
  · exact .inr (le_of_lt h)

theorem eq_zero_or_pos (a : E0) : a = 0 ∨ (0 : E0) < a := by
  by_cases h : a = 0
  · exact .inl h
  · exact .inr (pos_of_ne_zero h)

theorem le_zero_iff {a : E0} : a ≤ 0 ↔ a = 0 := by
  constructor
  · intro h; exact le_antisymm h (zero_le a)
  · rintro rfl; exact le_refl 0

theorem raw_ltb_cons_self : (x : RawE0) → (r : RawE0) → RawE0.ltb x (.cons x r) = true
  | .zero, _ => rfl
  | .cons e rx, r => by
    have hne : e ≠ .cons e rx := by
      intro h
      have hs : sizeOf e = sizeOf (RawE0.cons e rx) := congrArg sizeOf h
      rw [RawE0.cons.sizeOf_spec] at hs
      omega
    dsimp only [RawE0.ltb]
    rw [beq_false_of_ne hne]
    exact raw_ltb_cons_self e rx

theorem lt_omegaPow_self (a : E0) : a < omegaPow a :=
  raw_ltb_cons_self a.val .zero

theorem omegaPow_pos (a : E0) : (0 : E0) < omegaPow a := rfl

theorem omegaPow_ne_zero (a : E0) : omegaPow a ≠ 0 := by
  intro h; injection h with hv; cases hv

theorem omegaPow_strictMono {a b : E0} (h : a < b) : omegaPow a < omegaPow b := by
  change RawE0.ltb (.cons a.val .zero) (.cons b.val .zero) = true
  simp only [RawE0.ltb]
  have hne : a.val ≠ b.val := fun heq => ne_of_lt h (Subtype.ext heq)
  rw [beq_false_of_ne hne]
  exact h

theorem omegaPow_inj {a b : E0} (h : omegaPow a = omegaPow b) : a = b := by
  injection h with hv
  injection hv with he
  exact Subtype.ext he

theorem omegaPow_lt_iff {a b : E0} : omegaPow a < omegaPow b ↔ a < b := by
  constructor
  · intro h
    rcases lt_trichotomy a b with hab | rfl | hba
    · exact hab
    · exact absurd h (lt_irrefl _)
    · exact absurd h (lt_asymm (omegaPow_strictMono hba))
  · exact omegaPow_strictMono

theorem omegaPow_le_iff {a b : E0} : omegaPow a ≤ omegaPow b ↔ a ≤ b := by
  rw [← not_lt_iff_le, ← not_lt_iff_le, omegaPow_lt_iff]

theorem raw_tail_lt_cons : (e r : RawE0) → RawE0.isCNF (.cons e r) = true →
    RawE0.ltb r (.cons e r) = true
  | _, .zero, _ => rfl
  | e, .cons e2 r2, hcnf => by
    simp only [RawE0.isCNF, Bool.and_eq_true, Bool.not_eq_true'] at hcnf
    rcases hcnf with ⟨⟨hle, _⟩, hr⟩
    simp only [RawE0.ltb]
    by_cases heq : e2 = e
    · subst heq
      simp only [beq_self_eq_true, ↓reduceIte]
      exact raw_tail_lt_cons e2 r2 hr
    · rw [beq_false_of_ne heq]
      simp only [Bool.false_eq_true, ↓reduceIte]
      cases h : RawE0.ltb e2 e with
      | true => rfl
      | false => exact absurd (RawE0.ltb_total e e2 hle h) (Ne.symm heq)

/-! ## 2. Ordinal Addition Properties (`add_assoc`, monotonicity, `ω^θ` closure) -/

@[simp] theorem zero_add (a : E0) : (0 : E0) + a = a := by
  rcases a with ⟨av, ha⟩
  apply Subtype.ext
  cases av <;> rfl

@[simp] theorem add_zero (a : E0) : a + (0 : E0) = a := by
  rcases a with ⟨av, ha⟩
  apply Subtype.ext
  cases av <;> rfl

@[simp] theorem rawAdd_zero_left : (a : RawE0) → rawAdd .zero a = a
  | .zero => rfl
  | .cons _ _ => rfl

@[simp] theorem rawAdd_zero_right : (a : RawE0) → rawAdd a .zero = a
  | .zero => rfl
  | .cons _ _ => rfl

theorem rawAdd_assoc : (a b c : RawE0) →
    rawAdd (rawAdd a b) c = rawAdd a (rawAdd b c)
  | .zero, b, c => rfl
  | a, .zero, c => by rw [rawAdd_zero_right, rawAdd_zero_left]
  | a, b, .zero => by rw [rawAdd_zero_right, rawAdd_zero_right]
  | .cons ea ra, .cons eb rb, .cons ec rc => by
    dsimp only [rawAdd]
    cases h_ab : RawE0.ltb ea eb with
    | true =>
      rw [if_pos rfl]
      cases h_bc : RawE0.ltb eb ec with
      | true =>
        have h_ac : RawE0.ltb ea ec = true := RawE0.ltb_trans ea eb ec h_ab h_bc
        rw [if_pos rfl]
        dsimp only [rawAdd]
        rw [if_pos h_bc, if_pos h_ac]
      | false =>
        rw [if_neg (by decide)]
        dsimp only [rawAdd]
        rw [if_neg (by simp [h_bc]), if_pos h_ab]
    | false =>
      rw [if_neg (by decide)]
      cases h_bc : RawE0.ltb eb ec with
      | true =>
        rw [if_pos rfl]
        cases h_ac : RawE0.ltb ea ec with
        | true =>
          dsimp only [rawAdd]
          rw [if_pos h_ac]
          have ih := rawAdd_assoc ra (.cons eb rb) (.cons ec rc)
          dsimp only [rawAdd] at ih
          rw [if_pos h_bc] at ih
          -- wait: lhs is rawAdd (.cons ea (rawAdd ra (.cons eb rb))) (.cons ec rc)
          rw [if_pos h_ac]
        | false =>
          dsimp only [rawAdd]
          rw [if_neg (by simp [h_ac]), if_neg (by simp [h_ac])]
          congr 1
          have ih := rawAdd_assoc ra (.cons eb rb) (.cons ec rc)
          dsimp only [rawAdd] at ih
          rw [if_pos h_bc] at ih
          exact ih
      | false =>
        rw [if_neg (by decide)]
        have h_ac : RawE0.ltb ea ec = false := by
          cases h : RawE0.ltb ea ec with
          | false => rfl
          | true =>
            by_cases heq : ea = eb
            · subst heq; rw [h] at h_bc; exact nomatch h_bc
            · have h_ba : RawE0.ltb eb ea = true := by
                cases h2 : RawE0.ltb eb ea with
                | true => rfl
                | false => exact absurd (RawE0.ltb_total ea eb h_ab h2) heq
              have := RawE0.ltb_trans eb ea ec h_ba h
              rw [this] at h_bc; exact nomatch h_bc
        dsimp only [rawAdd]
        rw [if_neg (by simp [h_ac]), if_neg (by simp [h_ab])]
        congr 1
        have ih := rawAdd_assoc ra (.cons eb rb) (.cons ec rc)
        dsimp only [rawAdd] at ih
        rw [if_neg (by simp [h_bc])] at ih
        exact ih

theorem add_assoc (a b c : E0) : a + b + c = a + (b + c) :=
  Subtype.ext (rawAdd_assoc a.val b.val c.val)

theorem rawAdd_lt_right : (a b c : RawE0) →
    RawE0.ltb b c = true → RawE0.ltb (rawAdd a b) (rawAdd a c) = true
  | .zero, b, c, hbc => hbc
  | .cons ea ra, .zero, .zero, hbc => nomatch hbc
  | .cons ea ra, .zero, .cons ec rc, _ => by
    dsimp only [rawAdd]
    cases hac : RawE0.ltb ea ec with
    | true =>
      rw [if_pos rfl]
      have hne : ea ≠ ec := by intro h; subst h; rw [RawE0.ltb_irrefl] at hac; cases hac
      dsimp only [RawE0.ltb]
      rw [beq_false_of_ne hne, if_neg (by decide)]
      exact hac
    | false =>
      rw [if_neg (by decide)]
      dsimp only [RawE0.ltb]
      rw [beq_self_eq_true, if_pos rfl]
      have ih := rawAdd_lt_right ra .zero (.cons ec rc) rfl
      rwa [rawAdd_zero_right] at ih
  | .cons _ _, .cons _ _, .zero, hbc => nomatch hbc
  | .cons ea ra, .cons eb rb, .cons ec rc, hbc => by
    have heb_le_ec : RawE0.ltb (.cons ec rc) (.cons eb rb) = false := RawE0.ltb_asym _ _ hbc
    dsimp only [RawE0.ltb] at heb_le_ec
    have hec_eb : RawE0.ltb ec eb = false := by
      by_cases heq : ec = eb
      · subst heq; exact RawE0.ltb_irrefl ec
      · rw [beq_false_of_ne heq, if_neg (by decide)] at heb_le_ec; exact heb_le_ec
    dsimp only [rawAdd]
    cases hab : RawE0.ltb ea eb with
    | true =>
      have hac : RawE0.ltb ea ec = true := by
        by_cases heq : eb = ec
        · subst heq; exact hab
        · have hlt_eb_ec : RawE0.ltb eb ec = true := by
            cases h : RawE0.ltb eb ec with
            | true => rfl
            | false => exact absurd (RawE0.ltb_total eb ec h hec_eb) heq
          exact RawE0.ltb_trans ea eb ec hab hlt_eb_ec
      rw [if_pos rfl, if_pos hac]
      exact hbc
    | false =>
      rw [if_neg (by decide)]
      cases hac : RawE0.ltb ea ec with
      | true =>
        rw [if_pos rfl]
        have hne : ea ≠ ec := by
          intro h; subst h; rw [RawE0.ltb_irrefl] at hac; exact nomatch hac
        dsimp only [RawE0.ltb]
        rw [beq_false_of_ne hne, if_neg (by decide)]
        exact hac
      | false =>
        rw [if_neg (by decide)]
        dsimp only [RawE0.ltb]
        rw [beq_self_eq_true, if_pos rfl]
        exact rawAdd_lt_right ra (.cons eb rb) (.cons ec rc) hbc

theorem add_lt_add_left {b c : E0} (h : b < c) (a : E0) : a + b < a + c :=
  rawAdd_lt_right a.val b.val c.val h

theorem add_le_add_left {b c : E0} (h : b ≤ c) (a : E0) : a + b ≤ a + c := by
  rcases le_iff_lt_or_eq.mp h with hlt | rfl
  · exact le_of_lt (add_lt_add_left hlt a)
  · exact le_refl _

theorem add_left_cancel {a b c : E0} (h : a + b = a + c) : b = c := by
  rcases lt_trichotomy b c with hlt | heq | hgt
  · have := add_lt_add_left hlt a; rw [h] at this; exact absurd this (lt_irrefl _)
  · exact heq
  · have := add_lt_add_left hgt a; rw [h] at this; exact absurd this (lt_irrefl _)

theorem lt_add_of_pos_right (a : E0) {b : E0} (hb : (0 : E0) < b) : a < a + b := by
  have := add_lt_add_left hb a
  rwa [add_zero] at this

theorem le_add_right (a b : E0) : a ≤ a + b := by
  rcases eq_zero_or_pos b with rfl | hb
  · rw [add_zero]; exact le_refl a
  · exact le_of_lt (lt_add_of_pos_right a hb)

theorem raw_le_add_left : (a c : RawE0) → RawE0.isCNF c = true →
    RawE0.ltb (rawAdd a c) c = false
  | .zero, c, _ => by simp [rawAdd, RawE0.ltb_irrefl]
  | .cons _ _, .zero, _ => rfl
  | .cons ea ra, .cons ec rc, hc => by
    simp only [rawAdd]
    cases hac : RawE0.ltb ea ec with
    | true => simp [RawE0.ltb_irrefl]
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      by_cases heq : ea = ec
      · subst heq
        simp only [RawE0.ltb, beq_self_eq_true, ↓reduceIte]
        have h1 : RawE0.ltb rc (.cons ea rc) = true := raw_tail_lt_cons ea rc hc
        have h2 : RawE0.ltb (rawAdd ra (.cons ea rc)) (.cons ea rc) = false :=
          raw_le_add_left ra (.cons ea rc) hc
        by_cases heq2 : rawAdd ra (.cons ea rc) = .cons ea rc
        · rw [heq2]; exact RawE0.ltb_asym _ _ h1
        · have hlt2 : RawE0.ltb (.cons ea rc) (rawAdd ra (.cons ea rc)) = true := by
            cases h : RawE0.ltb (.cons ea rc) (rawAdd ra (.cons ea rc)) with
            | true => rfl
            | false => exact absurd (RawE0.ltb_total _ _ h h2) (Ne.symm heq2)
          exact RawE0.ltb_asym _ _ (RawE0.ltb_trans _ _ _ h1 hlt2)
      · simp only [RawE0.ltb, beq_false_of_ne heq, Bool.false_eq_true, ↓reduceIte, hac]

theorem le_add_left (a c : E0) : c ≤ a + c :=
  raw_le_add_left a.val c.val c.property

theorem rawAdd_le_left : (a b c : RawE0) → RawE0.isCNF c = true →
    RawE0.ltb b a = false → RawE0.ltb (rawAdd b c) (rawAdd a c) = false
  | .zero, .zero, c, _, _ => by simp [rawAdd, RawE0.ltb_irrefl]
  | .cons _ _, .zero, _, _, hle => nomatch hle
  | .zero, b, c, hc, _ => by simpa [rawAdd] using raw_le_add_left b c hc
  | .cons _ _, .cons _ _, .zero, _, hle => by simpa [rawAdd] using hle
  | .cons ea ra, .cons eb rb, .cons ec rc, hc, hle => by
    simp only [RawE0.ltb] at hle
    by_cases heq : eb = ea
    · subst heq
      simp only [beq_self_eq_true, ↓reduceIte] at hle
      simp only [rawAdd]
      cases hac : RawE0.ltb eb ec with
      | true => simp [RawE0.ltb_irrefl]
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, RawE0.ltb, beq_self_eq_true]
        exact rawAdd_le_left ra rb (.cons ec rc) hc hle
    · rw [beq_false_of_ne heq] at hle
      simp only [Bool.false_eq_true, ↓reduceIte] at hle
      have h_ea_eb : RawE0.ltb ea eb = true := by
        cases h : RawE0.ltb ea eb with
        | true => rfl
        | false => exact absurd (RawE0.ltb_total eb ea hle h) heq
      simp only [rawAdd]
      cases hbc : RawE0.ltb eb ec with
      | true =>
        have hac : RawE0.ltb ea ec = true := RawE0.ltb_trans ea eb ec h_ea_eb hbc
        simp [hac, RawE0.ltb_irrefl]
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        cases hac : RawE0.ltb ea ec with
        | true =>
          simp only [↓reduceIte]
          have hraw := raw_le_add_left (.cons eb rb) (.cons ec rc) hc
          dsimp only [rawAdd] at hraw
          rw [if_neg (by simp [hbc])] at hraw
          exact hraw
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte, RawE0.ltb, beq_false_of_ne heq, hle]

theorem add_le_add_right {a b : E0} (h : a ≤ b) (c : E0) : a + c ≤ b + c :=
  rawAdd_le_left a.val b.val c.val c.property h

theorem add_lt_omegaPow {a b θ : E0} (ha : a < omegaPow θ) (hb : b < omegaPow θ) :
    a + b < omegaPow θ := by
  rcases a with ⟨av, _⟩; rcases b with ⟨bv, _⟩; rcases θ with ⟨θv, hθ⟩
  cases av with
  | zero => rw [show (⟨RawE0.zero, _⟩ : E0) = 0 from rfl, zero_add]; exact hb
  | cons ea ra =>
    cases bv with
    | zero => rw [show (⟨RawE0.zero, _⟩ : E0) = 0 from rfl, add_zero]; exact ha
    | cons eb rb =>
      change RawE0.ltb (rawAdd (.cons ea ra) (.cons eb rb)) (.cons θv .zero) = true
      simp only [rawAdd]
      split
      · exact hb
      · change RawE0.ltb (.cons ea _) (.cons θv .zero) = true
        change RawE0.ltb (.cons ea ra) (.cons θv .zero) = true at ha
        simp only [RawE0.ltb] at ha ⊢
        by_cases heq : ea = θv
        · subst heq; simp only [beq_self_eq_true, ↓reduceIte] at ha; cases ha
        · rw [beq_false_of_ne heq] at ha ⊢; exact ha

theorem omegaPow_absorb_left {a b : E0} (h : a < b) : omegaPow a + omegaPow b = omegaPow b := by
  apply Subtype.ext
  change rawAdd (.cons a.val .zero) (.cons b.val .zero) = .cons b.val .zero
  dsimp only [rawAdd]
  have hlt : RawE0.ltb a.val b.val = true := h
  rw [if_pos hlt]

theorem exists_add_of_le {a b : E0} (h : a ≤ b) : ∃ c : E0, a + c = b := by
  rcases a with ⟨av, ha⟩; rcases b with ⟨bv, hb⟩
  revert av ha h
  induction bv with
  | zero =>
    intro av ha h
    have heq0 : (⟨av, ha⟩ : E0) = 0 := le_zero_iff.mp h
    exact ⟨0, by rw [heq0, add_zero]; rfl⟩
  | cons eb rb _ ihrb =>
    intro av ha h
    cases av with
    | zero => exact ⟨⟨.cons eb rb, hb⟩, zero_add _⟩
    | cons ea ra =>
      have ⟨hea, hra⟩ := isCNF_tail ha
      have ⟨heb, hrb⟩ := isCNF_tail hb
      change RawE0.ltb (.cons eb rb) (.cons ea ra) = false at h
      simp only [RawE0.ltb] at h
      by_cases heq : eb = ea
      · subst heq
        simp only [beq_self_eq_true, ↓reduceIte] at h
        obtain ⟨⟨cv, hc⟩, hsum⟩ := ihrb hrb ra hra h
        refine ⟨⟨cv, hc⟩, Subtype.ext ?_⟩
        have hval : rawAdd ra cv = rb := congrArg Subtype.val hsum
        cases cv with
        | zero =>
          rw [rawAdd_zero_right] at hval; subst hval; rfl
        | cons ec rc =>
          have h_le : RawE0.ltb eb ec = false := by
            cases hbad : RawE0.ltb eb ec with
            | false => rfl
            | true =>
              have hrb_eq : rb = rawAdd ra (.cons ec rc) := hval.symm
              have h_head_ge : ∀ u : RawE0, RawE0.ltb eb ec = true →
                  ∃ eh rh, rawAdd u (.cons ec rc) = .cons eh rh ∧ RawE0.ltb eb eh = true := by
                intro u hlt
                induction u with
                | zero => exact ⟨ec, rc, rfl, hlt⟩
                | cons eu ru _ =>
                  dsimp only [rawAdd]
                  cases huec : RawE0.ltb eu ec with
                  | true => exact ⟨ec, rc, if_pos rfl, hlt⟩
                  | false =>
                    refine ⟨eu, rawAdd ru (.cons ec rc), if_neg (by decide), ?_⟩
                    by_cases heu : eu = ec
                    · subst heu; exact hlt
                    · have h_ec_eu : RawE0.ltb ec eu = true := by
                        cases h2 : RawE0.ltb ec eu with
                        | true => rfl
                        | false => exact absurd (RawE0.ltb_total eu ec huec h2) heu
                      exact RawE0.ltb_trans eb ec eu hlt h_ec_eu
              obtain ⟨eh, rh, heq_add, hlt_eh⟩ := h_head_ge ra hbad
              rw [heq_add] at hrb_eq; subst hrb_eq
              simp only [RawE0.isCNF, Bool.and_eq_true, Bool.not_eq_true'] at hb
              rw [hb.1.1] at hlt_eh; exact nomatch hlt_eh
          change rawAdd (.cons eb ra) (.cons ec rc) = .cons eb rb
          dsimp only [rawAdd]
          rw [if_neg (by simp [h_le]), hval]
      · rw [beq_false_of_ne heq] at h
        simp only [Bool.false_eq_true, ↓reduceIte] at h
        have hlt : RawE0.ltb ea eb = true := by
          cases h2 : RawE0.ltb ea eb with
          | true => rfl
          | false => exact absurd (RawE0.ltb_total eb ea h h2) heq
        refine ⟨⟨.cons eb rb, hb⟩, Subtype.ext ?_⟩
        change rawAdd (.cons ea ra) (.cons eb rb) = .cons eb rb
        dsimp only [rawAdd]
        rw [if_pos hlt]

/-! ## 3. Normal Sums (`rawAppend`, `IsNormalAdd`) and Successor/Limit Structure -/

def rawAppend : RawE0 → RawE0 → RawE0
  | .zero, v => v
  | .cons e r, v => .cons e (rawAppend r v)

@[simp] theorem rawAppend_zero : (u : RawE0) → rawAppend u .zero = u
  | .zero => rfl
  | .cons e r => by simp [rawAppend, rawAppend_zero r]

theorem rawAppend_assoc : (u v w : RawE0) →
    rawAppend (rawAppend u v) w = rawAppend u (rawAppend v w)
  | .zero, _, _ => rfl
  | .cons e r, v, w => by simp [rawAppend, rawAppend_assoc r v w]

theorem rawAppend_ne_zero {u v : RawE0} (hv : v ≠ .zero) : rawAppend u v ≠ .zero := by
  cases u <;> simp [rawAppend, hv]

theorem rawAppend_isCNF_parts : (u v : RawE0) →
    RawE0.isCNF (rawAppend u v) = true → RawE0.isCNF u = true ∧ RawE0.isCNF v = true
  | .zero, v, h => ⟨rfl, h⟩
  | .cons e .zero, v, h => by
    cases v with
    | zero => exact ⟨h, rfl⟩
    | cons ev rv =>
      simp only [rawAppend, RawE0.isCNF, Bool.and_eq_true] at h
      exact ⟨h.1.2, h.2⟩
  | .cons e1 (.cons e2 r), v, h => by
    simp only [rawAppend, RawE0.isCNF, Bool.and_eq_true] at h
    obtain ⟨hu, hv⟩ := rawAppend_isCNF_parts (.cons e2 r) v h.2
    exact ⟨by simp [RawE0.isCNF, h.1.1, h.1.2, hu], hv⟩

theorem rawAppend_head_ge : (u : RawE0) → (eu ev rv : RawE0) →
    RawE0.isCNF (.cons eu (rawAppend u (.cons ev rv))) = true →
    RawE0.ltb eu ev = false
  | .zero, eu, ev, rv, h => by
    simp only [rawAppend, RawE0.isCNF, Bool.and_eq_true, Bool.not_eq_true'] at h
    exact h.1.1
  | .cons e2 r2, eu, ev, rv, h => by
    simp only [rawAppend, RawE0.isCNF, Bool.and_eq_true, Bool.not_eq_true'] at h
    have h1 : RawE0.ltb eu e2 = false := h.1.1
    have h2 : RawE0.ltb e2 ev = false := rawAppend_head_ge r2 e2 ev rv h.2
    cases hbad : RawE0.ltb eu ev with
    | false => rfl
    | true =>
      by_cases heq : eu = e2
      · subst heq; rw [h2] at hbad; exact nomatch hbad
      · have h_e2_eu : RawE0.ltb e2 eu = true := by
          cases h3 : RawE0.ltb e2 eu with
          | true => rfl
          | false => exact absurd (RawE0.ltb_total eu e2 h1 h3) heq
        have := RawE0.ltb_trans e2 eu ev h_e2_eu hbad
        rw [h2] at this; exact nomatch this

theorem rawAdd_eq_rawAppend : (u v : RawE0) →
    RawE0.isCNF (rawAppend u v) = true → rawAdd u v = rawAppend u v
  | .zero, v, _ => rfl
  | .cons e r, .zero, _ => by simp [rawAdd, rawAppend]
  | .cons eu ru, .cons ev rv, h => by
    have hle : RawE0.ltb eu ev = false := rawAppend_head_ge ru eu ev rv h
    have ⟨_, htail⟩ := isCNF_tail h
    simp [rawAdd, rawAppend, hle, rawAdd_eq_rawAppend ru (.cons ev rv) htail]

/-- `a + b` is a normal sum (F3): no CNF term of `a` is absorbed by `b`. -/
def IsNormalAdd (a b : E0) : Prop :=
  RawE0.isCNF (rawAppend a.val b.val) = true

theorem isNormalAdd_zero_left (b : E0) : IsNormalAdd 0 b := b.property

theorem isNormalAdd_zero_right (a : E0) : IsNormalAdd a 0 := by
  change RawE0.isCNF (rawAppend a.val .zero) = true
  rw [rawAppend_zero]; exact a.property

theorem normalAdd_val {a b : E0} (h : IsNormalAdd a b) :
    (a + b).val = rawAppend a.val b.val :=
  rawAdd_eq_rawAppend a.val b.val h

theorem isSuccRaw_cons_cons (e e2 r2 : RawE0) :
    isSuccRaw (.cons e (.cons e2 r2)) = isSuccRaw (.cons e2 r2) := by
  cases e <;> rfl

theorem rawAppend_repeatOmega_one (e : RawE0) : (k : Nat) →
    rawAppend (repeatOmega e k) (.cons e .zero) = repeatOmega e (k + 1)
  | 0 => rfl
  | k + 1 => by simp [repeatOmega, rawAppend, rawAppend_repeatOmega_one e k]

theorem isSuccRaw_rawAppend : (u v : RawE0) → v ≠ .zero →
    isSuccRaw (rawAppend u v) = isSuccRaw v
  | .zero, _, _ => rfl
  | .cons e r, v, hv => by
    have hne : rawAppend r v ≠ .zero := rawAppend_ne_zero hv
    dsimp only [rawAppend]
    cases hrv : rawAppend r v with
    | zero => exact absurd hrv hne
    | cons eh rh =>
      rw [isSuccRaw_cons_cons]
      have ih := isSuccRaw_rawAppend r v hv
      rw [hrv] at ih
      exact ih

theorem rawFund_rawAppend (n : Nat) : (u v : RawE0) → v ≠ .zero →
    rawFund n (rawAppend u v) = rawAppend u (rawFund n v)
  | .zero, _, _ => rfl
  | .cons e r, v, hv => by
    have hne : rawAppend r v ≠ .zero := rawAppend_ne_zero hv
    dsimp only [rawAppend]
    cases hrv : rawAppend r v with
    | zero => exact absurd hrv hne
    | cons eh rh =>
      dsimp only [rawFund]
      have ih := rawFund_rawAppend n r v hv
      rw [hrv] at ih
      rw [ih]

theorem isSucc_normalAdd {a b : E0} (h : IsNormalAdd a b) (hb : b ≠ 0) :
    (a + b).isSucc = b.isSucc := by
  change isSuccRaw (a + b).val = isSuccRaw b.val
  rw [normalAdd_val h]
  exact isSuccRaw_rawAppend a.val b.val (fun hv => hb (Subtype.ext hv))

theorem add_ne_zero_of_right {a b : E0} (hb : b ≠ 0) : a + b ≠ 0 := by
  have : (0 : E0) < b := pos_of_ne_zero hb
  have : a < a + b := lt_add_of_pos_right a this
  exact ne_of_gt (lt_of_le_of_lt (zero_le a) this)

/-- Lemma A.2(c): Normal sums commute with fundamental sequences and stay normal. -/
theorem fund_normalAdd {a b : E0} (h : IsNormalAdd a b) (hb : b ≠ 0) (n : Nat) :
    fund (a + b) n = a + fund b n ∧ IsNormalAdd a (fund b n) := by
  have hab_ne : a + b ≠ 0 := add_ne_zero_of_right hb
  have hbv : b.val ≠ .zero := fun hv => hb (Subtype.ext hv)
  have h_eq_raw : rawFund n (a + b).val = rawAppend a.val (fund b n).val := by
    rw [normalAdd_val h, rawFund_rawAppend n a.val b.val hbv]
    simp [fund, dif_neg hb]
  have h_cnf : RawE0.isCNF (rawAppend a.val (fund b n).val) = true := by
    rw [← h_eq_raw]
    exact (rawFund_props n (a + b).val (a + b).property (fun hv => hab_ne (Subtype.ext hv))).1
  have hn_norm : IsNormalAdd a (fund b n) := h_cnf
  refine ⟨Subtype.ext ?_, hn_norm⟩
  rw [normalAdd_val hn_norm]
  simp only [fund, dif_neg hab_ne, h_eq_raw]

theorem rawAppend_one_isCNF : (u : RawE0) → RawE0.isCNF u = true →
    RawE0.isCNF (rawAppend u (.cons .zero .zero)) = true
  | .zero, _ => rfl
  | .cons e .zero, hu => by
    have he : RawE0.isCNF e = true := hu
    change (!RawE0.ltb e .zero && RawE0.isCNF e && true) = true
    have hle : RawE0.ltb e .zero = false := by cases e <;> rfl
    simp [hle, he]
  | .cons e1 (.cons e2 r), hu => by
    simp only [RawE0.isCNF, Bool.and_eq_true] at hu
    have ih := rawAppend_one_isCNF (.cons e2 r) hu.2
    simp only [rawAppend, RawE0.isCNF, Bool.and_eq_true]
    exact ⟨hu.1, ih⟩

theorem isNormalAdd_one (a : E0) : IsNormalAdd a 1 :=
  rawAppend_one_isCNF a.val a.property

theorem add_one_ne_zero (a : E0) : a + 1 ≠ 0 :=
  add_ne_zero_of_right (omegaPow_ne_zero 0)

@[simp] theorem isSucc_add_one (a : E0) : (a + 1).isSucc = true := by
  rw [isSucc_normalAdd (isNormalAdd_one a) (omegaPow_ne_zero 0)]
  rfl

@[simp] theorem fund_add_one (a : E0) (n : Nat) : fund (a + 1) n = a := by
  rw [(fund_normalAdd (isNormalAdd_one a) (omegaPow_ne_zero 0) n).1]
  have h1 : fund 1 n = 0 := Subtype.ext rfl
  rw [h1, add_zero]

theorem predSuccRaw_of_isSuccRaw_true : (w : RawE0) → (n : Nat) →
    isSuccRaw w = true → predSuccRaw w = some (rawFund n w)
  | .zero, _, h => nomatch h
  | .cons .zero .zero, _, _ => rfl
  | .cons (.cons _ _) .zero, _, h => nomatch h
  | .cons e (.cons e2 r2), n, h => by
    rw [isSuccRaw_cons_cons] at h
    simp only [predSuccRaw, rawFund, predSuccRaw_of_isSuccRaw_true (.cons e2 r2) n h]

theorem predSuccRaw_of_isSuccRaw_false : (w : RawE0) →
    isSuccRaw w = false → predSuccRaw w = none
  | .zero, _ => rfl
  | .cons .zero .zero, h => nomatch h
  | .cons (.cons _ _) .zero, _ => rfl
  | .cons e (.cons e2 r2), h => by
    rw [isSuccRaw_cons_cons] at h
    simp only [predSuccRaw, predSuccRaw_of_isSuccRaw_false (.cons e2 r2) h]

theorem rawAdd_one_of_isSuccRaw : (w : RawE0) → isSuccRaw w = true →
    rawAppend (rawFund 0 w) (.cons .zero .zero) = w
  | .zero, h => nomatch h
  | .cons .zero .zero, _ => rfl
  | .cons (.cons _ _) .zero, h => nomatch h
  | .cons e (.cons e2 r2), h => by
    rw [isSuccRaw_cons_cons] at h
    simp [rawFund, rawAppend, rawAdd_one_of_isSuccRaw (.cons e2 r2) h]

theorem fund_zero_add_one_of_isSucc {a : E0} (h : a.isSucc = true) :
    fund a 0 + 1 = a := by
  have ha : a ≠ 0 := by intro h0; subst h0; cases h
  apply Subtype.ext
  rw [normalAdd_val (isNormalAdd_one (fund a 0))]
  simp only [fund, dif_neg ha]
  exact rawAdd_one_of_isSuccRaw a.val h

theorem fund_eq_of_isSucc {a : E0} (h : a.isSucc = true) (n : Nat) :
    fund a n = fund a 0 := by
  rw [← fund_zero_add_one_of_isSucc h, fund_add_one, fund_add_one]

theorem trichotomy_succ_limit (a : E0) :
    a = 0 ∨ a.isSucc = true ∨ (a ≠ 0 ∧ a.isSucc = false ∧ a.isLimit = true) := by
  by_cases ha : a = 0
  · exact .inl ha
  · cases hs : a.isSucc with
    | true => exact .inr (.inl rfl)
    | false =>
      refine .inr (.inr ⟨ha, rfl, ?_⟩)
      have hv : (a.val != .zero) = true := by
        cases h : a.val with
        | zero => exact absurd (Subtype.ext h) ha
        | cons _ _ => rfl
      change ((a.val != .zero) && !isSuccRaw a.val) = true
      change isSuccRaw a.val = false at hs
      simp [hv, hs]

theorem isLimit_iff {a : E0} : a.isLimit = true ↔ a ≠ 0 ∧ a.isSucc = false := by
  rcases trichotomy_succ_limit a with rfl | hs | ⟨hne, hns, hlim⟩
  · constructor
    · intro hl; cases hl
    · rintro ⟨hne, _⟩; exact absurd rfl hne
  · refine ⟨fun hl => ?_, fun ⟨_, hns⟩ => by rw [hs] at hns; cases hns⟩
    change ((a.val != .zero) && !a.isSucc) = true at hl
    rw [hs] at hl; simp at hl
  · exact ⟨fun _ => ⟨hne, hns⟩, fun _ => hlim⟩

theorem lt_succ_iff_le {a b : E0} : a < b + 1 ↔ a ≤ b := by
  constructor
  · intro h
    rcases lt_trichotomy a b with hab | rfl | hba
    · exact le_of_lt hab
    · exact le_refl a
    · have ⟨c, hc⟩ := exists_add_of_le (le_of_lt hba)
      have hc_ne : c ≠ 0 := by
        intro hc0; subst hc0; rw [add_zero] at hc; subst hc; exact lt_irrefl _ hba
      have h1_le_c : (1 : E0) ≤ c := by
        rcases c with ⟨cv, hccnf⟩
        cases cv with
        | zero => exact absurd rfl hc_ne
        | cons ec rc =>
          change RawE0.ltb (.cons ec rc) (.cons .zero .zero) = false
          dsimp only [RawE0.ltb]
          by_cases heq : ec = .zero
          · subst heq; rw [beq_self_eq_true, if_pos rfl]; cases rc <;> rfl
          · rw [beq_false_of_ne heq, if_neg (by decide)]; cases ec <;> rfl
      have hle : b + 1 ≤ b + c := add_le_add_left h1_le_c b
      rw [hc] at hle
      exact absurd h (not_lt_iff_le.mpr hle)
  · intro h
    exact lt_of_le_of_lt h (lt_add_of_pos_right b (omegaPow_pos 0))

theorem succ_le_of_lt {a b : E0} (h : a < b) : a + 1 ≤ b := by
  exact not_lt_iff_le.mp (fun hbad => lt_irrefl a (lt_of_lt_of_le h (lt_succ_iff_le.mp hbad)))

theorem add_ofNat_lt_of_isLimit {a lam : E0} (hlim : lam.isLimit = true) (ha : a < lam) :
    ∀ z : Nat, a + ofNat z < lam
  | 0 => by simpa [ofNat] using ha
  | z + 1 => by
    have ih := add_ofNat_lt_of_isLimit hlim ha z
    have hle : a + ofNat z + 1 ≤ lam := succ_le_of_lt ih
    rcases le_iff_lt_or_eq.mp hle with hlt | heq
    · simpa [ofNat, add_assoc] using hlt
    · have hs : lam.isSucc = true := by rw [← heq]; exact isSucc_add_one _
      have ⟨_, hns⟩ := isLimit_iff.mp hlim
      rw [hs] at hns; cases hns

/-! ## 4. Unfolding Equations for `H` and `F`, and Lemma A.8 -/

@[simp] theorem H_zero (x : Nat) : H 0 x = x := by
  rw [H]; simp

theorem H_succ_of_isSucc {a : E0} (hs : a.isSucc = true) (x : Nat) :
    H a x = H (fund a 0) (x + 1) := by
  have ha : a ≠ 0 := by intro h0; subst h0; cases hs
  rw [H]; simp [ha, hs]

@[simp] theorem H_add_one (a : E0) (x : Nat) : H (a + 1) x = H a (x + 1) := by
  rw [H_succ_of_isSucc (isSucc_add_one a), fund_add_one]

theorem H_of_isLimit {a : E0} (hl : a.isLimit = true) (x : Nat) :
    H a x = H (fund a x) x := by
  obtain ⟨ha, hns⟩ := isLimit_iff.mp hl
  rw [H]; simp [ha, hns]

@[simp] theorem H_ofNat : (m x : Nat) → H (ofNat m) x = x + m
  | 0, x => by simp [ofNat]
  | m + 1, x => by
    simp only [ofNat, H_add_one, H_ofNat m (x + 1)]
    omega

@[simp] theorem F_zero (x : Nat) : F 0 x = x + 1 := by
  rw [F]; simp

theorem F_succ_of_isSucc {a : E0} (hs : a.isSucc = true) (x : Nat) :
    F a x = iterNat (F (fund a 0)) (x + 1) x := by
  have ha : a ≠ 0 := by intro h0; subst h0; cases hs
  rw [F]; simp [ha, hs]

@[simp] theorem F_add_one (a : E0) (x : Nat) : F (a + 1) x = iterNat (F a) (x + 1) x := by
  rw [F_succ_of_isSucc (isSucc_add_one a), fund_add_one]

theorem F_of_isLimit {a : E0} (hl : a.isLimit = true) (x : Nat) :
    F a x = F (fund a x) x := by
  obtain ⟨ha, hns⟩ := isLimit_iff.mp hl
  rw [F]; simp [ha, hns]

/-- Lemma A.8(a): On normal sums `a + b`, `H (a + b) x = H a (H b x)`. -/
theorem H_add_normal (a b : E0) (h : IsNormalAdd a b) (x : Nat) :
    H (a + b) x = H a (H b x) := by
  rcases trichotomy_succ_limit b with rfl | hs | ⟨hb, _, hl⟩
  · simp
  · have hb : b ≠ 0 := by intro h0; subst h0; cases hs
    have hs_ab : (a + b).isSucc = true := by rw [isSucc_normalAdd h hb, hs]
    obtain ⟨hf_eq, hf_norm⟩ := fund_normalAdd h hb 0
    have hlt : fund b 0 < b := fund_lt hb 0
    rw [H_succ_of_isSucc hs_ab, hf_eq, H_succ_of_isSucc hs]
    exact H_add_normal a (fund b 0) hf_norm (x + 1)
  · have hs_ab : (a + b).isLimit = true := by
      rw [isLimit_iff]
      exact ⟨add_ne_zero_of_right hb, by rw [isSucc_normalAdd h hb, (isLimit_iff.mp hl).2]⟩
    obtain ⟨hf_eq, hf_norm⟩ := fund_normalAdd h hb x
    have hlt : fund b x < b := fund_lt hb x
    rw [H_of_isLimit hs_ab, hf_eq, H_of_isLimit hl]
    exact H_add_normal a (fund b x) hf_norm x
termination_by b

def repeatOmegaE0 (e : E0) (k : Nat) : E0 :=
  ⟨repeatOmega e.val k, repeatOmega_isCNF e.val e.property k⟩

theorem repeatOmega_normalAdd (e : E0) (k : Nat) :
    IsNormalAdd (omegaPow e) (repeatOmegaE0 e k) ∧
    omegaPow e + repeatOmegaE0 e k = repeatOmegaE0 e (k + 1) := by
  have hcnf : RawE0.isCNF (rawAppend (omegaPow e).val (repeatOmegaE0 e k).val) = true :=
    repeatOmega_isCNF e.val e.property (k + 1)
  refine ⟨hcnf, Subtype.ext ?_⟩
  rw [normalAdd_val hcnf]
  rfl

theorem H_repeatOmegaE0 (e : E0) : (k x : Nat) →
    H (repeatOmegaE0 e k) x = iterNat (H (omegaPow e)) k x
  | 0, x => H_zero x
  | k + 1, x => by
    obtain ⟨hnorm, hsum⟩ := repeatOmega_normalAdd e k
    rw [← hsum, H_add_normal _ _ hnorm, H_repeatOmegaE0 e k x]
    rfl

theorem isLimit_omegaPow_of_ne_zero {a : E0} (ha : a ≠ 0) : (omegaPow a).isLimit = true := by
  rw [isLimit_iff]
  refine ⟨omegaPow_ne_zero a, ?_⟩
  rcases a with ⟨av, ha_cnf⟩
  cases av with
  | zero => exact absurd rfl ha
  | cons _ _ => rfl

theorem fund_omegaPow_of_isSucc {a : E0} (hs : a.isSucc = true) (x : Nat) :
    fund (omegaPow a) x = repeatOmegaE0 (fund a 0) (x + 1) := by
  have ha : a ≠ 0 := by intro h0; subst h0; cases hs
  apply Subtype.ext
  have hne_om : omegaPow a ≠ 0 := omegaPow_ne_zero a
  simp only [fund, dif_neg hne_om, dif_neg ha]
  rcases a with ⟨av, ha_cnf⟩
  cases av with
  | zero => exact absurd rfl ha
  | cons ee er =>
    change rawFund x (.cons (.cons ee er) .zero) = repeatOmega (rawFund 0 (.cons ee er)) (x + 1)
    have hps : predSuccRaw (.cons ee er) = some (rawFund 0 (.cons ee er)) :=
      predSuccRaw_of_isSuccRaw_true (.cons ee er) 0 hs
    simp [rawFund, hps]

theorem fund_omegaPow_of_isLimit {a : E0} (hl : a.isLimit = true) (x : Nat) :
    fund (omegaPow a) x = omegaPow (fund a x) := by
  obtain ⟨ha, hns⟩ := isLimit_iff.mp hl
  apply Subtype.ext
  have hne_om : omegaPow a ≠ 0 := omegaPow_ne_zero a
  simp only [fund, dif_neg hne_om, dif_neg ha]
  rcases a with ⟨av, ha_cnf⟩
  cases av with
  | zero => exact absurd rfl ha
  | cons ee er =>
    change rawFund x (.cons (.cons ee er) .zero) = .cons (rawFund x (.cons ee er)) .zero
    have hps : predSuccRaw (.cons ee er) = none :=
      predSuccRaw_of_isSuccRaw_false (.cons ee er) hns
    simp [rawFund, hps]

/-- Lemma A.8(b): `H (ω^α) x = F α x` for every `α < ε₀`. -/
theorem H_omegaPow_eq_F (a : E0) (x : Nat) : H (omegaPow a) x = F a x := by
  rcases trichotomy_succ_limit a with rfl | hs | ⟨ha, _, hl⟩
  · change H 1 x = F 0 x
    have : (1 : E0) = 0 + 1 := Subtype.ext rfl
    rw [this, H_add_one, H_zero, F_zero]
  · have ha : a ≠ 0 := by intro h0; subst h0; cases hs
    have hlt : fund a 0 < a := fund_lt ha 0
    have ih : H (omegaPow (fund a 0)) = F (fund a 0) := by
      funext y; exact H_omegaPow_eq_F (fund a 0) y
    rw [H_of_isLimit (isLimit_omegaPow_of_ne_zero ha), fund_omegaPow_of_isSucc hs,
        H_repeatOmegaE0, ih, F_succ_of_isSucc hs]
  · have hlt : fund a x < a := fund_lt ha x
    rw [H_of_isLimit (isLimit_omegaPow_of_ne_zero ha), fund_omegaPow_of_isLimit hl,
        H_omegaPow_eq_F (fund a x) x, F_of_isLimit hl]
termination_by a

/-! ## 5. Reachability `α ⇒_y β` and Monotonicity of `H` and `F` (Lemmas A.3–A.7) -/

inductive Reaches (y : Nat) : E0 → E0 → Prop where
  | refl (a : E0) : Reaches y a a
  | step {a b : E0} : a ≠ 0 → Reaches y (fund a y) b → Reaches y a b

theorem Reaches.trans {y : Nat} {a b c : E0}
    (h1 : Reaches y a b) (h2 : Reaches y b c) : Reaches y a c := by
  induction h1 with
  | refl _ => exact h2
  | step hne _ ih => exact .step hne (ih h2)

theorem Reaches.single {y : Nat} {a : E0} (hne : a ≠ 0) : Reaches y a (fund a y) :=
  .step hne (.refl _)

/-- Lemma A.3: Passing through a normal suffix `a + b ⇒_q a`. -/
theorem reaches_normal_prefix (q : Nat) (a b : E0) (h : IsNormalAdd a b) :
    Reaches q (a + b) a := by
  by_cases hb : b = 0
  · subst hb; rw [add_zero]; exact .refl a
  · have hlt : fund b q < b := fund_lt hb q
    obtain ⟨hfeq, hfnorm⟩ := fund_normalAdd h hb q
    refine .step (add_ne_zero_of_right hb) ?_
    rw [hfeq]
    exact reaches_normal_prefix q a (fund b q) hfnorm
termination_by b

theorem repeatOmegaE0_succ_right (γ : E0) (k : Nat) :
    repeatOmegaE0 γ (k + 1) = repeatOmegaE0 γ k + omegaPow γ := by
  apply Subtype.ext
  have hcnf_r : RawE0.isCNF (rawAppend (repeatOmega γ.val k) (.cons γ.val .zero)) = true := by
    rw [rawAppend_repeatOmega_one γ.val k]; exact repeatOmega_isCNF γ.val γ.property (k + 1)
  change repeatOmega γ.val (k + 1) = rawAdd (repeatOmega γ.val k) (.cons γ.val .zero)
  rw [rawAdd_eq_rawAppend _ _ hcnf_r, rawAppend_repeatOmega_one γ.val k]

theorem reaches_repeatOmega_down (q : Nat) (ρ γ : E0) (hnorm : IsNormalAdd ρ (omegaPow γ)) :
    (j : Nat) → IsNormalAdd ρ (repeatOmegaE0 γ (j + 1)) →
    Reaches q (ρ + repeatOmegaE0 γ (j + 1)) (ρ + omegaPow γ)
  | 0, _ => by
    have : repeatOmegaE0 γ 1 = omegaPow γ := rfl
    rw [this]; exact .refl _
  | j + 1, hj => by
    have h1 : IsNormalAdd ρ (repeatOmegaE0 γ (j + 1)) := by
      have hj' : RawE0.isCNF (rawAppend ρ.val (repeatOmega γ.val (j + 2))) = true := hj
      rw [← rawAppend_repeatOmega_one γ.val (j + 1), ← rawAppend_assoc] at hj'
      exact (rawAppend_isCNF_parts _ _ hj').1
    have h2 : IsNormalAdd (ρ + repeatOmegaE0 γ (j + 1)) (omegaPow γ) := by
      change RawE0.isCNF (rawAppend (ρ + repeatOmegaE0 γ (j + 1)).val (.cons γ.val .zero)) = true
      rw [normalAdd_val h1, rawAppend_assoc]
      change RawE0.isCNF (rawAppend ρ.val (rawAppend (repeatOmega γ.val (j + 1)) (.cons γ.val .zero))) = true
      rw [rawAppend_repeatOmega_one γ.val (j + 1)]
      exact hj
    have hsplit : ρ + repeatOmegaE0 γ (j + 2) = (ρ + repeatOmegaE0 γ (j + 1)) + omegaPow γ := by
      rw [repeatOmegaE0_succ_right γ (j + 1), add_assoc]
    rw [hsplit]
    exact Reaches.trans (reaches_normal_prefix q _ _ h2) (reaches_repeatOmega_down q ρ γ hnorm j h1)

/-- Lemma A.4: Exponent lifting `β ⇒_q β'` implies `ρ + ω^β ⇒_q ρ + ω^β'` when normal. -/
theorem reaches_omegaPow_lift (q : Nat) (ρ : E0) {β β' : E0}
    (hnorm : IsNormalAdd ρ (omegaPow β)) (h : Reaches q β β') :
    Reaches q (ρ + omegaPow β) (ρ + omegaPow β') ∧ IsNormalAdd ρ (omegaPow β') := by
  induction h with
  | refl _ => exact ⟨.refl _, hnorm⟩
  | @step b c hb _ ih =>
    have hstep : Reaches q (ρ + omegaPow b) (ρ + omegaPow (fund b q)) ∧
                 IsNormalAdd ρ (omegaPow (fund b q)) := by
      obtain ⟨hfeq, hfnorm⟩ := fund_normalAdd hnorm (omegaPow_ne_zero b) q
      rcases trichotomy_succ_limit b with rfl | hs | ⟨_, _, hl_b⟩
      · exact absurd rfl hb
      · have hfund_om := fund_omegaPow_of_isSucc hs q
        rw [hfund_om] at hfeq hfnorm
        have heq_f : fund b q = fund b 0 := fund_eq_of_isSucc hs q
        rw [heq_f]
        have hnorm_single : IsNormalAdd ρ (omegaPow (fund b 0)) := by
          have hfn' : RawE0.isCNF (rawAppend ρ.val (.cons (fund b 0).val (repeatOmega (fund b 0).val q))) = true := hfnorm
          have heq_a : rawAppend (.cons (fund b 0).val .zero) (repeatOmega (fund b 0).val q) =
                       .cons (fund b 0).val (repeatOmega (fund b 0).val q) := rfl
          rw [← heq_a, ← rawAppend_assoc] at hfn'
          exact (rawAppend_isCNF_parts _ _ hfn').1
        refine ⟨.step (add_ne_zero_of_right (omegaPow_ne_zero b)) ?_, hnorm_single⟩
        rw [hfeq]
        exact reaches_repeatOmega_down q ρ (fund b 0) hnorm_single q hfnorm
      · have hfund_om := fund_omegaPow_of_isLimit hl_b q
        rw [hfund_om] at hfeq hfnorm
        refine ⟨.step (add_ne_zero_of_right (omegaPow_ne_zero b)) ?_, hfnorm⟩
        rw [hfeq]; exact .refl _
    obtain ⟨hr2, hn2⟩ := ih hstep.2
    exact ⟨Reaches.trans hstep.1 hr2, hn2⟩

/-- Split a non-zero CNF raw ordinal into `(prefix, lastExponent)`. -/
def rawSplitLast : RawE0 → RawE0 × RawE0
  | .zero => (.zero, .zero)
  | .cons e .zero => (.zero, e)
  | .cons e (.cons e2 r2) =>
    let (pre, last) := rawSplitLast (.cons e2 r2)
    (.cons e pre, last)

theorem rawSplitLast_spec : (w : RawE0) → RawE0.isCNF w = true → w ≠ .zero →
    let (pre, last) := rawSplitLast w
    w = rawAppend pre (.cons last .zero) ∧ RawE0.isCNF pre = true ∧ RawE0.isCNF last = true
  | .zero, _, hne => absurd rfl hne
  | .cons e .zero, hw, _ => ⟨rfl, rfl, hw⟩
  | .cons e (.cons e2 r2), hw, _ => by
    have ⟨_, hr⟩ := isCNF_tail hw
    obtain ⟨heq, _, hlast⟩ := rawSplitLast_spec (.cons e2 r2) hr (fun h => nomatch h)
    dsimp only [rawSplitLast]
    have heq_top : RawE0.cons e (.cons e2 r2) =
        rawAppend (.cons e (rawSplitLast (.cons e2 r2)).1) (.cons (rawSplitLast (.cons e2 r2)).2 .zero) := by
      dsimp only [rawAppend]; rw [← heq]
    rw [heq_top] at hw
    have ⟨hpre_e, _⟩ := rawAppend_isCNF_parts (.cons e (rawSplitLast (.cons e2 r2)).1) (.cons (rawSplitLast (.cons e2 r2)).2 .zero) hw
    exact ⟨heq_top, hpre_e, hlast⟩

theorem splitLast_limit {lam : E0} (hl : lam.isLimit = true) :
    ∃ ρ δ : E0, δ ≠ 0 ∧ IsNormalAdd ρ (omegaPow δ) ∧ lam = ρ + omegaPow δ := by
  obtain ⟨hne, hns⟩ := isLimit_iff.mp hl
  have hspec := rawSplitLast_spec lam.val lam.property (fun hv => hne (Subtype.ext hv))
  rcases hspec with ⟨happ, hpre_cnf, hlast_cnf⟩
  let ρ : E0 := ⟨(rawSplitLast lam.val).1, hpre_cnf⟩
  let δ : E0 := ⟨(rawSplitLast lam.val).2, hlast_cnf⟩
  have hnorm : IsNormalAdd ρ (omegaPow δ) := by
    change RawE0.isCNF (rawAppend (rawSplitLast lam.val).1 (.cons (rawSplitLast lam.val).2 .zero)) = true
    rw [← happ]; exact lam.property
  have hlam : lam = ρ + omegaPow δ := by
    apply Subtype.ext
    rw [normalAdd_val hnorm]
    exact happ
  have hδ : δ ≠ 0 := by
    intro h0
    have : omegaPow δ = 1 := by rw [h0]; rfl
    rw [hlam, this] at hns
    rw [isSucc_add_one] at hns; cases hns
  exact ⟨ρ, δ, hδ, hnorm, hlam⟩

/-- Lemma A.5: Consecutive terms of a fundamental sequence satisfy `λ[n + 1] ⇒_q λ[n]`. -/
theorem reaches_fund_succ (lam : E0) (hl : lam.isLimit = true) (n q : Nat) :
    Reaches q (fund lam (n + 1)) (fund lam n) := by
  obtain ⟨ρ, δ, hδ, hnorm, hlam⟩ := splitLast_limit hl
  have hlt_δ : δ < lam := by
    have h1 : δ < omegaPow δ := lt_omegaPow_self δ
    have h2 : omegaPow δ ≤ ρ + omegaPow δ := le_add_left ρ (omegaPow δ)
    rw [← hlam] at h2
    exact lt_of_lt_of_le h1 h2
  obtain ⟨hfn1, hnorm1⟩ := fund_normalAdd hnorm (omegaPow_ne_zero δ) (n + 1)
  obtain ⟨hfn0, hnorm0⟩ := fund_normalAdd hnorm (omegaPow_ne_zero δ) n
  rw [hlam, hfn1, hfn0]
  rcases trichotomy_succ_limit δ with rfl | hs | ⟨_, _, hl_δ⟩
  · exact absurd rfl hδ
  · rw [fund_omegaPow_of_isSucc hs (n + 1), fund_omegaPow_of_isSucc hs n]
    have hnorm_n : IsNormalAdd ρ (repeatOmegaE0 (fund δ 0) (n + 1)) := by
      rwa [fund_omegaPow_of_isSucc hs n] at hnorm0
    have hnorm_n1 : IsNormalAdd ρ (repeatOmegaE0 (fund δ 0) (n + 2)) := by
      rwa [fund_omegaPow_of_isSucc hs (n + 1)] at hnorm1
    have hnorm_step : IsNormalAdd (ρ + repeatOmegaE0 (fund δ 0) (n + 1)) (omegaPow (fund δ 0)) := by
      change RawE0.isCNF (rawAppend (ρ + repeatOmegaE0 (fund δ 0) (n + 1)).val (.cons (fund δ 0).val .zero)) = true
      rw [normalAdd_val hnorm_n, rawAppend_assoc]
      change RawE0.isCNF (rawAppend ρ.val (rawAppend (repeatOmega (fund δ 0).val (n + 1)) (.cons (fund δ 0).val .zero))) = true
      rw [rawAppend_repeatOmega_one (fund δ 0).val (n + 1)]
      exact hnorm_n1
    rw [repeatOmegaE0_succ_right (fund δ 0) (n + 1), ← add_assoc]
    exact reaches_normal_prefix q _ _ hnorm_step
  · rw [fund_omegaPow_of_isLimit hl_δ (n + 1), fund_omegaPow_of_isLimit hl_δ n]
    rw [fund_omegaPow_of_isLimit hl_δ (n + 1)] at hnorm1
    have ih := reaches_fund_succ δ hl_δ n q
    exact (reaches_omegaPow_lift q ρ hnorm1 ih).1
termination_by lam

private theorem H_le_along_reaches_below (a : E0)
    (ih : ∀ γ : E0, γ < a → ∀ x : Nat, H γ x < H γ (x + 1))
    {γ0 β : E0} {y : Nat} (hr : Reaches y γ0 β) (hγ0 : γ0 < a) :
    H β y ≤ H γ0 y := by
  induction hr with
  | refl _ => exact Nat.le_refl _
  | @step γ c hne _ ihr =>
    have hlt_f : fund γ y < γ := fund_lt hne y
    have hlt_a : fund γ y < a := lt_trans hlt_f hγ0
    have hstep : H (fund γ y) y ≤ H γ y := by
      rcases trichotomy_succ_limit γ with rfl | hs | ⟨_, _, hl⟩
      · exact absurd rfl hne
      · rw [H_succ_of_isSucc hs, ← fund_eq_of_isSucc hs y]
        exact Nat.le_of_lt (ih (fund γ y) hlt_a y)
      · rw [H_of_isLimit hl]; exact Nat.le_refl _
    exact Nat.le_trans (ihr hlt_a) hstep

/-- Lemma A.6: `H_α` is strictly increasing for every `α < ε₀`. -/
theorem H_strictMono (a : E0) (x : Nat) : H a x < H a (x + 1) := by
  rcases trichotomy_succ_limit a with rfl | hs | ⟨ha, _, hl⟩
  · simp [H_zero]
  · have ha : a ≠ 0 := by intro h0; subst h0; cases hs
    have hlt : fund a 0 < a := fund_lt ha 0
    rw [H_succ_of_isSucc hs, H_succ_of_isSucc hs]
    exact H_strictMono (fund a 0) (x + 1)
  · rw [H_of_isLimit hl x, H_of_isLimit hl (x + 1)]
    have hlt_x : fund a x < a := fund_lt ha x
    have hlt_x1 : fund a (x + 1) < a := fund_lt ha (x + 1)
    have h1 : H (fund a x) x < H (fund a x) (x + 1) := H_strictMono (fund a x) x
    have ih_below : ∀ γ : E0, γ < a → ∀ z : Nat, H γ z < H γ (z + 1) :=
      fun γ _ z => H_strictMono γ z
    have h2 : H (fund a x) (x + 1) ≤ H (fund a (x + 1)) (x + 1) :=
      H_le_along_reaches_below a ih_below (reaches_fund_succ a hl x (x + 1)) hlt_x1
    exact Nat.lt_of_lt_of_le h1 h2
termination_by a

theorem H_mono (a : E0) {x y : Nat} (h : x ≤ y) : H a x ≤ H a y := by
  induction h with
  | refl => exact Nat.le_refl _
  | @step m _ ih => exact Nat.le_trans ih (Nat.le_of_lt (H_strictMono a m))

theorem H_strictMono_iff (a : E0) {x y : Nat} (h : x < y) : H a x < H a y := by
  have h1 : x + 1 ≤ y := h
  exact Nat.lt_of_lt_of_le (H_strictMono a x) (H_mono a h1)

theorem x_le_H (a : E0) (x : Nat) : x ≤ H a x := by
  rcases trichotomy_succ_limit a with rfl | hs | ⟨ha, _, hl⟩
  · simp
  · have ha : a ≠ 0 := by intro h0; subst h0; cases hs
    have hlt : fund a 0 < a := fund_lt ha 0
    rw [H_succ_of_isSucc hs]
    exact Nat.le_trans (Nat.le_succ x) (x_le_H (fund a 0) (x + 1))
  · have hlt : fund a x < a := fund_lt ha x
    rw [H_of_isLimit hl]
    exact x_le_H (fund a x) x
termination_by a

/-- Strict monotonicity of `F_α` follows immediately from `H_{ω^α} = F_α`! -/
theorem F_strictMono (a : E0) (x : Nat) : F a x < F a (x + 1) := by
  rw [← H_omegaPow_eq_F, ← H_omegaPow_eq_F]
  exact H_strictMono (omegaPow a) x

theorem F_mono (a : E0) {x y : Nat} (h : x ≤ y) : F a x ≤ F a y := by
  rw [← H_omegaPow_eq_F, ← H_omegaPow_eq_F]
  exact H_mono (omegaPow a) h

theorem F_strictMono_of_lt (a : E0) {x y : Nat} (h : x < y) : F a x < F a y := by
  rw [← H_omegaPow_eq_F, ← H_omegaPow_eq_F]
  exact H_strictMono_iff (omegaPow a) h

theorem lt_F_self (a : E0) (x : Nat) : x < F a x := by
  rcases trichotomy_succ_limit a with rfl | hs | ⟨ha, _, hl⟩
  · simp [F_zero]
  · rw [F_succ_of_isSucc hs]
    have ha : a ≠ 0 := by intro h0; subst h0; cases hs
    have hlt_a : fund a 0 < a := fund_lt ha 0
    have hstep : ∀ k, x ≤ iterNat (F (fund a 0)) k x := by
      intro k; induction k with
      | zero => exact Nat.le_refl _
      | succ k ihk =>
        exact Nat.le_trans ihk (Nat.le_of_lt (lt_F_self (fund a 0) (iterNat (F (fund a 0)) k x)))
    exact Nat.lt_of_le_of_lt (hstep x) (lt_F_self (fund a 0) (iterNat (F (fund a 0)) x x))
  · have hlt_a : fund a x < a := fund_lt ha x
    rw [F_of_isLimit hl]
    exact lt_F_self (fund a x) x
termination_by a

/-- Corollary A.7: Hardy functions decrease along `⇒_y` descents. -/
theorem H_le_of_reaches {y : Nat} {a b : E0} (h : Reaches y a b) : H b y ≤ H a y := by
  induction h with
  | refl _ => exact Nat.le_refl _
  | @step γ c hne _ ih =>
    refine Nat.le_trans ih ?_
    rcases trichotomy_succ_limit γ with rfl | hs | ⟨_, _, hl⟩
    · exact absurd rfl hne
    · rw [H_succ_of_isSucc hs, ← fund_eq_of_isSucc hs y]
      exact Nat.le_of_lt (H_strictMono (fund γ y) y)
    · rw [H_of_isLimit hl]; exact Nat.le_refl _

/-! ## 6. Norm, Gap Lemma (A.9), Norm Lemma (A.10), Corollary A.11, and Tower Cofinality (F6) -/

@[simp] theorem rawNorm_zero : rawNorm .zero = 0 := rawNorm.eq_1

theorem max_mono_left {a1 a2 b : Nat} (h : a1 ≤ a2) : Nat.max a1 b ≤ Nat.max a2 b := by
  exact Nat.max_le.mpr ⟨Nat.le_trans h (Nat.le_max_left a2 b), Nat.le_max_right a2 b⟩

theorem rawNorm_tail_le (e : RawE0) : (r : RawE0) → rawNorm r ≤ rawNorm (.cons e r)
  | .zero => by rw [rawNorm_zero]; exact Nat.zero_le _
  | .cons e2 r2 => by
    rw [rawNorm.eq_2 e (.cons e2 r2)]
    dsimp only [countRun]
    by_cases h : (e2 == e) = true
    · simp only [h, ↓reduceIte]
      have eqe : e2 = e := eq_of_beq h
      subst eqe
      rw [rawNorm.eq_2 e2 r2]
      exact max_mono_left (max_mono_left (Nat.le_succ _))
    · simp only [h, Bool.false_eq_true, ↓reduceIte]
      exact Nat.le_max_right _ _

theorem rawNorm_exp_le (e r : RawE0) : rawNorm e ≤ rawNorm (.cons e r) := by
  rw [rawNorm.eq_2]
  exact Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_left _ _)

theorem countRun_spec (e : RawE0) : (r : RawE0) →
    let (k, tail) := countRun e r
    (.cons e r = rawAppend (repeatOmega e (k + 1)) tail) ∧
    (∀ eh rh, tail = .cons eh rh → eh ≠ e)
  | .zero => ⟨rfl, fun _ _ h => nomatch h⟩
  | .cons e2 r2 => by
    dsimp only [countRun]
    by_cases h : (e2 == e) = true
    · simp only [h, ↓reduceIte]
      have heq : e2 = e := eq_of_beq h
      subst heq
      obtain ⟨ih1, ih2⟩ := countRun_spec e2 r2
      refine ⟨?_, ih2⟩
      dsimp only [repeatOmega, rawAppend] at ih1 ⊢
      rw [← ih1]
    · simp only [h, Bool.false_eq_true, ↓reduceIte]
      refine ⟨rfl, fun eh rh heq => ?_⟩
      injection heq with h1 _
      subst h1
      intro hc; subst hc; simp at h

theorem raw_ltb_repeatOmega (γ tail : RawE0) : (j m : Nat) →
    RawE0.isCNF (rawAppend (repeatOmega γ (j + 1)) tail) = true →
    (∀ eh rh, tail = .cons eh rh → eh ≠ γ) →
    j < m →
    RawE0.ltb (rawAppend (repeatOmega γ (j + 1)) tail) (repeatOmega γ (m + 1)) = true
  | 0, m + 1, hcnf, hne_hd, _ => by
    dsimp only [repeatOmega, rawAppend] at hcnf ⊢
    simp only [RawE0.ltb, beq_self_eq_true, ↓reduceIte]
    cases tail with
    | zero => rfl
    | cons eh rh =>
      simp only [RawE0.isCNF, Bool.and_eq_true, Bool.not_eq_true'] at hcnf
      have hle : RawE0.ltb γ eh = false := hcnf.1.1
      have hne : eh ≠ γ := hne_hd eh rh rfl
      simp only [RawE0.ltb, beq_false_of_ne hne, Bool.false_eq_true, ↓reduceIte]
      cases h : RawE0.ltb eh γ with
      | true => rfl
      | false => exact absurd (RawE0.ltb_total γ eh hle h) (Ne.symm hne)
  | j + 1, 0, _, _, hlt => nomatch hlt
  | j + 1, m + 1, hcnf, hne_hd, hlt => by
    have ⟨_, htail_cnf⟩ := isCNF_tail hcnf
    change RawE0.ltb (.cons γ (rawAppend (repeatOmega γ (j + 1)) tail))
                     (.cons γ (repeatOmega γ (m + 1))) = true
    simp only [RawE0.ltb, beq_self_eq_true, ↓reduceIte]
    exact raw_ltb_repeatOmega γ tail j m htail_cnf hne_hd (Nat.lt_of_succ_lt_succ hlt)

/-- Lemma A.9 (Gap Lemma): If `λ` is a limit, `β < λ`, and `norm β ≤ n`, then `β < fund λ n`. -/
theorem gap_lemma_raw (n : Nat) : (lv : RawE0) → (hlcnf : RawE0.isCNF lv = true) →
    lv ≠ .zero → isSuccRaw lv = false →
    ∀ (bv : RawE0), RawE0.isCNF bv = true → RawE0.ltb bv lv = true → rawNorm bv ≤ n →
    RawE0.ltb bv (rawFund n lv) = true
  | .zero, _, hne, _, _, _, _, _ => absurd rfl hne
  | .cons .zero .zero, _, _, hns, _, _, _, _ => nomatch hns
  | .cons el .zero, hlcnf, _, hns, bv, hbcnf, hβ, hnorm => by
    cases el with
    | zero => cases hns
    | cons ee er =>
      have hel_cnf : RawE0.isCNF (.cons ee er) = true := hlcnf
      let δ : E0 := ⟨.cons ee er, hel_cnf⟩
      cases bv with
      | zero =>
        dsimp only [rawFund]
        cases predSuccRaw (.cons ee er) with
        | some _ => rfl
        | none => rfl
      | cons eb rb =>
        have ⟨heb_cnf, _⟩ := isCNF_tail hbcnf
        simp only [RawE0.ltb] at hβ
        have heb_lt : RawE0.ltb eb (.cons ee er) = true := by
          by_cases heq : eb = .cons ee er
          · subst heq; simp at hβ
          · rw [beq_false_of_ne heq] at hβ; exact hβ
        dsimp only [rawFund]
        cases hps : predSuccRaw (.cons ee er) with
        | some γ =>
          have hsucc : δ.isSucc = true := by
            cases hs : isSuccRaw (.cons ee er) with
            | true => exact hs
            | false => rw [predSuccRaw_of_isSuccRaw_false _ hs] at hps; cases hps
          have hγ_eq : γ = (fund δ 0).val := by
            have hps2 := predSuccRaw_of_isSuccRaw_true (.cons ee er) 0 hsucc
            rw [hps] at hps2
            exact Option.some.inj hps2
          have heb_le_γ : (⟨eb, heb_cnf⟩ : E0) ≤ fund δ 0 := by
            apply lt_succ_iff_le.mp
            rw [fund_zero_add_one_of_isSucc hsucc]
            exact heb_lt
          rcases le_iff_lt_or_eq.mp heb_le_γ with hlt_γ | heq_γ
          · change RawE0.ltb (.cons eb rb) (.cons γ (repeatOmega γ n)) = true
            have hlt_raw : RawE0.ltb eb γ = true := by rw [hγ_eq]; exact hlt_γ
            have hne_γ : eb ≠ γ := by
              intro hc; subst hc; rw [RawE0.ltb_irrefl] at hlt_raw; cases hlt_raw
            simp [RawE0.ltb, beq_false_of_ne hne_γ, hlt_raw]
          · have heb_eq_γ : eb = γ := by rw [hγ_eq, ← congrArg Subtype.val heq_γ]
            subst heb_eq_γ
            have hspec := countRun_spec eb rb
            rcases hspec with ⟨happ, htail_ne⟩
            have hk_lt_n : (countRun eb rb).1 < n := by
              rw [rawNorm.eq_2] at hnorm
              have hle1 : (countRun eb rb).1 + 1 ≤
                  Nat.max (Nat.max ((countRun eb rb).1 + 1) (rawNorm eb)) (rawNorm (countRun eb rb).2) :=
                Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_left _ _)
              exact Nat.lt_of_succ_le (Nat.le_trans hle1 hnorm)
            rw [happ]
            rw [happ] at hbcnf
            exact raw_ltb_repeatOmega eb (countRun eb rb).2 (countRun eb rb).1 n hbcnf htail_ne hk_lt_n
        | none =>
          have hns_el : isSuccRaw (.cons ee er) = false := by
            cases hs : isSuccRaw (.cons ee er) with
            | false => rfl
            | true => rw [predSuccRaw_of_isSuccRaw_true _ 0 hs] at hps; cases hps
          have heb_norm : rawNorm eb ≤ n := Nat.le_trans (rawNorm_exp_le eb rb) hnorm
          have ih := gap_lemma_raw n (.cons ee er) hel_cnf (fun h => nomatch h) hns_el
                       eb heb_cnf heb_lt heb_norm
          have hne_f : eb ≠ rawFund n (.cons ee er) := by
            intro hc; rw [← hc, RawE0.ltb_irrefl] at ih; cases ih
          simp [RawE0.ltb, beq_false_of_ne hne_f, ih]
  | .cons el (.cons e2 r2), hlcnf, _, hns, bv, hbcnf, hβ, hnorm => by
    have ⟨_, hrl_cnf⟩ := isCNF_tail hlcnf
    rw [isSuccRaw_cons_cons] at hns
    dsimp only [rawFund]
    cases bv with
    | zero => rfl
    | cons eb rb =>
      have ⟨_, hrb_cnf⟩ := isCNF_tail hbcnf
      simp only [RawE0.ltb] at hβ ⊢
      by_cases heq : eb = el
      · subst heq
        simp only [beq_self_eq_true, ↓reduceIte] at hβ ⊢
        have hrb_norm : rawNorm rb ≤ n := Nat.le_trans (rawNorm_tail_le eb rb) hnorm
        exact gap_lemma_raw n (.cons e2 r2) hrl_cnf (fun h => nomatch h) hns rb hrb_cnf hβ hrb_norm
      · rw [beq_false_of_ne heq] at hβ ⊢
        exact hβ
termination_by lv => sizeOf lv

theorem gap_lemma (lam : E0) (hl : lam.isLimit = true) {β : E0} {n : Nat}
    (hβ : β < lam) (hnorm : norm β ≤ n) : β < fund lam n := by
  obtain ⟨hne, hns⟩ := isLimit_iff.mp hl
  change RawE0.ltb β.val (fund lam n).val = true
  simp only [fund, dif_neg hne]
  exact gap_lemma_raw n lam.val lam.property (fun hv => hne (Subtype.ext hv)) hns
    β.val β.property hβ hnorm

/-- Lemma A.10 (Norm Lemma): If `β < α` and `norm β ≤ n`, then `α ⇒_n β`. -/
theorem norm_lemma (a : E0) {β : E0} {n : Nat}
    (hβ : β < a) (hnorm : norm β ≤ n) : Reaches n a β := by
  rcases trichotomy_succ_limit a with rfl | hs | ⟨ha, _, hl⟩
  · exact absurd hβ (not_lt_zero β)
  · have ha : a ≠ 0 := by intro h0; subst h0; cases hs
    have hle : β ≤ fund a 0 := by
      apply lt_succ_iff_le.mp
      rwa [fund_zero_add_one_of_isSucc hs]
    have hfeq : fund a n = fund a 0 := fund_eq_of_isSucc hs n
    rcases le_iff_lt_or_eq.mp hle with hlt | rfl
    · have hlt_a : fund a 0 < a := fund_lt ha 0
      refine .step ha ?_
      rw [hfeq]
      exact norm_lemma (fund a 0) hlt hnorm
    · refine .step ha ?_
      rw [hfeq]; exact .refl _
  · have hlt_f : β < fund a n := gap_lemma a hl hβ hnorm
    have hlt_a : fund a n < a := fund_lt ha n
    exact .step ha (norm_lemma (fund a n) hlt_f hnorm)
termination_by a

/-- Corollary A.11: If `β < α` and `norm β ≤ y`, then `H β y ≤ H α y`. -/
theorem H_le_of_lt_of_norm_le {β α : E0} {y : Nat}
    (hβ : β < α) (hnorm : norm β ≤ y) : H β y ≤ H α y :=
  H_le_of_reaches (norm_lemma α hβ hnorm)

/-! ### `(F6)` Towers `τ_s` and Cofinality in `ε₀` -/

@[simp] theorem tau_zero : tau 0 = 0 := rfl
@[simp] theorem tau_succ (s : Nat) : tau (s + 1) = omegaPow (tau s) := rfl

theorem tau_strictMono_step : (s : Nat) → tau s < tau (s + 1)
  | 0 => omegaPow_pos 0
  | s + 1 => omegaPow_strictMono (tau_strictMono_step s)

theorem tau_strictMono {a b : Nat} (h : a < b) : tau a < tau b := by
  induction h with
  | refl => exact tau_strictMono_step a
  | @step m _ ih => exact lt_trans ih (tau_strictMono_step m)

theorem tau_mono {a b : Nat} (h : a ≤ b) : tau a ≤ tau b := by
  rcases Nat.eq_or_lt_of_le h with rfl | hlt
  · exact le_refl _
  · exact le_of_lt (tau_strictMono hlt)

def rawHeight : RawE0 → Nat
  | .zero => 0
  | .cons e _ => rawHeight e + 1

theorem raw_lt_tau_height : (w : RawE0) → (hw : RawE0.isCNF w = true) →
    (⟨w, hw⟩ : E0) < tau (rawHeight w + 1)
  | .zero, _ => omegaPow_pos 0
  | .cons e r, hw => by
    have ⟨he, _⟩ := isCNF_tail hw
    have ih : (⟨e, he⟩ : E0) < tau (rawHeight e + 1) := raw_lt_tau_height e he
    change RawE0.ltb (.cons e r) (.cons (tau (rawHeight e + 1)).val .zero) = true
    simp only [RawE0.ltb]
    have hne : e ≠ (tau (rawHeight e + 1)).val :=
      fun heq => ne_of_lt ih (Subtype.ext heq)
    rw [beq_false_of_ne hne]
    exact ih

/-- `(F6)` Every `β : E0` lies below some finite tower `tau s`. -/
theorem exists_lt_tau (β : E0) : ∃ s : Nat, β < tau s :=
  ⟨rawHeight β.val + 1, raw_lt_tau_height β.val β.property⟩

theorem norm_tau : (s : Nat) → norm (tau s) ≤ 1
  | 0 => by change rawNorm .zero ≤ 1; rw [rawNorm_zero]; decide
  | s + 1 => by
    change rawNorm (.cons (tau s).val .zero) ≤ 1
    rw [rawNorm.eq_2]
    have ih : rawNorm (tau s).val ≤ 1 := norm_tau s
    have hc : countRun (tau s).val .zero = (0, .zero) := rfl
    rw [hc, rawNorm_zero]
    exact Nat.max_le.mpr ⟨Nat.max_le.mpr ⟨Nat.le_refl 1, ih⟩, Nat.zero_le 1⟩

/-! ## 7. Finite Ordinals `ofNat`, `ω · k`, `ω² · α`, and `F_0, F_1, F_2, F_3` Bounds -/

theorem ofNat_eq_repeatOmega : (k : Nat) → (ofNat k).val = repeatOmega .zero k
  | 0 => rfl
  | k + 1 => by
    rw [ofNat, normalAdd_val (isNormalAdd_one (ofNat k)), ofNat_eq_repeatOmega k]
    exact rawAppend_repeatOmega_one .zero k

theorem ofNat_add (a b : Nat) : ofNat (a + b) = ofNat a + ofNat b := by
  induction b with
  | zero => simp [ofNat]
  | succ b ih =>
    change ofNat (a + b) + 1 = ofNat a + (ofNat b + 1)
    rw [ih, add_assoc]

theorem ofNat_strictMono {a b : Nat} (h : a < b) : ofNat a < ofNat b := by
  induction h with
  | refl => exact lt_add_of_pos_right (ofNat a) (omegaPow_pos 0)
  | @step m _ ih => exact lt_trans ih (lt_add_of_pos_right (ofNat m) (omegaPow_pos 0))

theorem ofNat_mono {a b : Nat} (h : a ≤ b) : ofNat a ≤ ofNat b := by
  rcases Nat.eq_or_lt_of_le h with rfl | hlt
  · exact le_refl _
  · exact le_of_lt (ofNat_strictMono hlt)

theorem ofNat_lt_omega (k : Nat) : ofNat k < omega := by
  rw [show (ofNat k) = ⟨repeatOmega .zero k, repeatOmega_isCNF .zero rfl k⟩ from Subtype.ext (ofNat_eq_repeatOmega k)]
  cases k with
  | zero => rfl
  | succ k => rfl

theorem omega_isLimit : omega.isLimit = true := rfl

theorem countRun_repeatOmega_zero : (k : Nat) → countRun .zero (repeatOmega .zero k) = (k, .zero)
  | 0 => rfl
  | k + 1 => by simp [repeatOmega, countRun, countRun_repeatOmega_zero k]

theorem norm_ofNat : (k : Nat) → norm (ofNat k) = k
  | 0 => rawNorm_zero
  | k + 1 => by
    change rawNorm (ofNat (k + 1)).val = k + 1
    rw [ofNat_eq_repeatOmega (k + 1), repeatOmega, rawNorm.eq_2, countRun_repeatOmega_zero k, rawNorm_zero]
    rfl

/-- `ω · k`: `k` copies of `ω = ω^1`. -/
def omegaMul (k : Nat) : E0 := repeatOmegaE0 1 k

@[simp] theorem omegaMul_zero : omegaMul 0 = 0 := rfl
theorem omegaMul_one : omegaMul 1 = omega := rfl

theorem omegaMul_succ (k : Nat) : omegaMul (k + 1) = omegaMul k + omega :=
  repeatOmegaE0_succ_right 1 k

theorem omegaMul_strictMono {a b : Nat} (h : a < b) : omegaMul a < omegaMul b := by
  induction h with
  | refl =>
    rw [omegaMul_succ]
    exact lt_add_of_pos_right _ (omegaPow_pos 1)
  | @step m _ ih =>
    rw [omegaMul_succ]
    exact lt_trans ih (lt_add_of_pos_right _ (omegaPow_pos 1))

theorem omegaMul_lt_omegaSq (k : Nat) : omegaMul k < omegaPow (ofNat 2) := by
  cases k with
  | zero => exact omegaPow_pos _
  | succ k =>
    change RawE0.ltb (.cons (1 : E0).val (repeatOmega (1 : E0).val k)) (.cons (ofNat 2).val .zero) = true
    have hlt : (1 : E0) < ofNat 2 := ofNat_strictMono (by decide : 1 < 2)
    have hne : (1 : E0).val ≠ (ofNat 2).val := fun h => ne_of_lt hlt (Subtype.ext h)
    dsimp only [RawE0.ltb]
    rw [beq_false_of_ne hne, if_neg (by decide)]
    exact hlt

theorem omegaMul_isLimit {k : Nat} (hk : 1 ≤ k) : (omegaMul k).isLimit = true := by
  cases k with
  | zero => omega
  | succ m =>
    rw [omegaMul_succ]
    have hnorm : IsNormalAdd (omegaMul m) omega := by
      change RawE0.isCNF (rawAppend (repeatOmega (1 : E0).val m) (.cons (1 : E0).val .zero)) = true
      rw [rawAppend_repeatOmega_one (1 : E0).val m]
      exact repeatOmega_isCNF (1 : E0).val (1 : E0).property (m + 1)
    rw [isLimit_iff]
    exact ⟨add_ne_zero_of_right (omegaPow_ne_zero 1),
      by rw [isSucc_normalAdd hnorm (omegaPow_ne_zero 1)]; rfl⟩

/-- Left multiplication `ω² · α`: maps every CNF exponent `e` of `α` to `2 + e`. -/
def rawOmegaSqMul : RawE0 → RawE0
  | .zero => .zero
  | .cons e r => .cons (rawAdd (ofNat 2).val e) (rawOmegaSqMul r)

theorem rawOmegaSqMul_isCNF : (w : RawE0) → RawE0.isCNF w = true →
    RawE0.isCNF (rawOmegaSqMul w) = true
  | .zero, _ => rfl
  | .cons e .zero, hw =>
    rawAdd_isCNF (ofNat 2).val e (ofNat 2).property hw
  | .cons e1 (.cons e2 r), hw => by
    simp only [RawE0.isCNF, Bool.and_eq_true, Bool.not_eq_true'] at hw
    rcases hw with ⟨⟨hle, he1⟩, hr⟩
    have ih := rawOmegaSqMul_isCNF (.cons e2 r) hr
    dsimp only [rawOmegaSqMul] at ih ⊢
    simp only [RawE0.isCNF, Bool.and_eq_true, Bool.not_eq_true']
    refine ⟨⟨?_, rawAdd_isCNF (ofNat 2).val e1 (ofNat 2).property he1⟩, ih⟩
    cases hbad : RawE0.ltb (rawAdd (ofNat 2).val e1) (rawAdd (ofNat 2).val e2) with
    | false => rfl
    | true =>
      by_cases heq : e1 = e2
      · subst heq; rw [RawE0.ltb_irrefl] at hbad; cases hbad
      · have h21 : RawE0.ltb e2 e1 = true := by
          cases h : RawE0.ltb e2 e1 with
          | true => rfl
          | false => exact absurd (RawE0.ltb_total e1 e2 hle h) heq
        have hlt21 := rawAdd_lt_right (ofNat 2).val e2 e1 h21
        rw [RawE0.ltb_asym _ _ hlt21] at hbad; cases hbad

def omegaSqMul (a : E0) : E0 :=
  ⟨rawOmegaSqMul a.val, rawOmegaSqMul_isCNF a.val a.property⟩

@[simp] theorem omegaSqMul_zero : omegaSqMul 0 = 0 := rfl

theorem rawOmegaSqMul_exp_ge_two : (w : RawE0) → RawE0.isCNF w = true →
    ∀ eh rh, rawOmegaSqMul w = .cons eh rh →
    RawE0.ltb eh (ofNat 2).val = false
  | .zero, _, _, _, h => nomatch h
  | .cons e _, hw, eh, _, h => by
    dsimp only [rawOmegaSqMul] at h
    injection h with h1 _
    subst h1
    change (ofNat 2) ≤ (ofNat 2 + ⟨e, (isCNF_tail hw).1⟩)
    exact le_add_right (ofNat 2) _

theorem rawOmegaSqMul_append_omegaMul_isCNF (k : Nat) :
    (w : RawE0) → RawE0.isCNF w = true →
    RawE0.isCNF (rawAppend (rawOmegaSqMul w) (repeatOmega (1 : E0).val k)) = true
  | .zero, _ => repeatOmega_isCNF (1 : E0).val (1 : E0).property k
  | .cons e .zero, hw => by
    have he2 : RawE0.isCNF (rawAdd (ofNat 2).val e) = true :=
      rawAdd_isCNF (ofNat 2).val e (ofNat 2).property hw
    dsimp only [rawOmegaSqMul, rawAppend]
    cases k with
    | zero => exact he2
    | succ m =>
      have h_om : RawE0.isCNF (.cons (1 : E0).val (repeatOmega (1 : E0).val m)) = true :=
        repeatOmega_isCNF (1 : E0).val (1 : E0).property (m + 1)
      change (!RawE0.ltb (rawAdd (ofNat 2).val e) (1 : E0).val &&
              RawE0.isCNF (rawAdd (ofNat 2).val e) &&
              RawE0.isCNF (.cons (1 : E0).val (repeatOmega (1 : E0).val m))) = true
      simp only [Bool.and_eq_true, Bool.not_eq_true']
      refine ⟨⟨?_, he2⟩, h_om⟩
      have h1_lt_2 : RawE0.ltb (1 : E0).val (ofNat 2).val = true :=
        ofNat_strictMono (by decide : 1 < 2)
      have h2_le : RawE0.ltb (rawAdd (ofNat 2).val e) (ofNat 2).val = false :=
        le_add_right (ofNat 2) ⟨e, hw⟩
      cases hbad : RawE0.ltb (rawAdd (ofNat 2).val e) (1 : E0).val with
      | false => rfl
      | true =>
        have := RawE0.ltb_trans _ _ _ hbad h1_lt_2
        rw [h2_le] at this; cases this
  | .cons e1 (.cons e2 r), hw => by
    have ⟨_, hr⟩ := isCNF_tail hw
    have hw_sq := rawOmegaSqMul_isCNF (.cons e1 (.cons e2 r)) hw
    dsimp only [rawOmegaSqMul] at hw_sq
    simp only [RawE0.isCNF, Bool.and_eq_true] at hw_sq
    have ih := rawOmegaSqMul_append_omegaMul_isCNF k (.cons e2 r) hr
    dsimp only [rawOmegaSqMul, rawAppend] at ih ⊢
    simp only [RawE0.isCNF, Bool.and_eq_true]
    exact ⟨hw_sq.1, ih⟩

theorem omegaSqMul_normal_omegaMul (a : E0) (k : Nat) :
    IsNormalAdd (omegaSqMul a) (omegaMul k) :=
  rawOmegaSqMul_append_omegaMul_isCNF k a.val a.property

theorem rawOmegaSqMul_isSuccRaw_false : (w : RawE0) → RawE0.isCNF w = true →
    isSuccRaw (rawOmegaSqMul w) = false
  | .zero, _ => rfl
  | .cons e .zero, hw => by
    dsimp only [rawOmegaSqMul]
    have h2_le : RawE0.ltb (rawAdd (ofNat 2).val e) (ofNat 2).val = false :=
      le_add_right (ofNat 2) ⟨e, hw⟩
    cases h : rawAdd (ofNat 2).val e with
    | zero => rw [h] at h2_le; cases h2_le
    | cons _ _ => rfl
  | .cons e1 (.cons e2 r), hw => by
    have ⟨_, hr⟩ := isCNF_tail hw
    dsimp only [rawOmegaSqMul]
    rw [isSuccRaw_cons_cons]
    exact rawOmegaSqMul_isSuccRaw_false (.cons e2 r) hr

theorem omegaSqMul_isLimit {a : E0} (ha : a ≠ 0) : (omegaSqMul a).isLimit = true := by
  rw [isLimit_iff]
  refine ⟨?_, rawOmegaSqMul_isSuccRaw_false a.val a.property⟩
  intro h0
  cases hv : a.val with
  | zero => exact ha (Subtype.ext hv)
  | cons e r =>
    have : (omegaSqMul a).val = .zero := congrArg Subtype.val h0
    simp [omegaSqMul, hv, rawOmegaSqMul] at this

theorem omegaSqMul_add_omegaMul_isLimit {a : E0} (ha : a ≠ 0) (k : Nat) :
    (omegaSqMul a + omegaMul k).isLimit = true := by
  cases k with
  | zero => simpa using omegaSqMul_isLimit ha
  | succ m =>
    have hnorm := omegaSqMul_normal_omegaMul a (m + 1)
    have hlim_om := omegaMul_isLimit (Nat.succ_pos m)
    obtain ⟨hne_om, hns_om⟩ := isLimit_iff.mp hlim_om
    rw [isLimit_iff]
    exact ⟨add_ne_zero_of_right hne_om, by rw [isSucc_normalAdd hnorm hne_om, hns_om]⟩

theorem rawOmegaSqMul_lt_with_omegaMul (k : Nat) :
    (bv av : RawE0) → RawE0.isCNF bv = true → RawE0.isCNF av = true →
    RawE0.ltb bv av = true →
    RawE0.ltb (rawAppend (rawOmegaSqMul bv) (repeatOmega (1 : E0).val k))
              (rawOmegaSqMul av) = true
  | .zero, .zero, _, _, hlt => nomatch hlt
  | .cons _ _, .zero, _, _, hlt => nomatch hlt
  | .zero, .cons ea ra, _, ha, _ => by
    dsimp only [rawOmegaSqMul, rawAppend]
    cases k with
    | zero => rfl
    | succ m =>
      dsimp only [repeatOmega]
      have ⟨hea, _⟩ := isCNF_tail ha
      have hlt2 : (1 : E0) < ofNat 2 + ⟨ea, hea⟩ :=
        lt_of_lt_of_le (ofNat_strictMono (by decide : 1 < 2)) (le_add_right (ofNat 2) _)
      have hne : (1 : E0).val ≠ rawAdd (ofNat 2).val ea :=
        fun heq => ne_of_lt hlt2 (Subtype.ext heq)
      dsimp only [RawE0.ltb]
      rw [beq_false_of_ne hne, if_neg (by decide)]
      exact hlt2
  | .cons eb rb, .cons ea ra, hb, ha, hlt => by
    have ⟨_, hrb⟩ := isCNF_tail hb
    have ⟨_, hra⟩ := isCNF_tail ha
    dsimp only [rawOmegaSqMul, rawAppend]
    simp only [RawE0.ltb] at hlt ⊢
    by_cases heq : eb = ea
    · subst heq
      simp only [beq_self_eq_true, ↓reduceIte] at hlt ⊢
      exact rawOmegaSqMul_lt_with_omegaMul k rb ra hrb hra hlt
    · rw [beq_false_of_ne heq] at hlt
      simp only [Bool.false_eq_true, ↓reduceIte] at hlt
      have hlt_add := rawAdd_lt_right (ofNat 2).val eb ea hlt
      have hne_add : rawAdd (ofNat 2).val eb ≠ rawAdd (ofNat 2).val ea := by
        intro hc; rw [hc, RawE0.ltb_irrefl] at hlt_add; cases hlt_add
      rw [beq_false_of_ne hne_add]
      exact hlt_add

/-- Crucial `5L` inter-block strict inequality: if `b < a`, then `ω² · b + ω · k < ω² · a`. -/
theorem omegaSqMul_add_omegaMul_lt {b a : E0} (h : b < a) (k : Nat) :
    omegaSqMul b + omegaMul k < omegaSqMul a := by
  have hnorm := omegaSqMul_normal_omegaMul b k
  change RawE0.ltb (omegaSqMul b + omegaMul k).val (omegaSqMul a).val = true
  rw [normalAdd_val hnorm]
  exact rawOmegaSqMul_lt_with_omegaMul k b.val a.val b.property a.property h

/-! ### Explicit Formulas for `F 1`, `F 2`, and Polynomial Domination by `F 3` -/

theorem iterNat_F_zero : (k x : Nat) → iterNat (F 0) k x = x + k
  | 0, x => rfl
  | k + 1, x => by simp [iterNat, F_zero, iterNat_F_zero k x]; omega

theorem F_one_eq (x : Nat) : F 1 x = 2 * x + 1 := by
  have h1 : (1 : E0) = 0 + 1 := Subtype.ext rfl
  rw [h1, F_add_one, iterNat_F_zero]
  omega

theorem H_omega_eq (x : Nat) : H omega x = 2 * x + 1 := by
  change H (omegaPow 1) x = 2 * x + 1
  rw [H_omegaPow_eq_F, F_one_eq]

theorem iterNat_F_one_succ : (k x : Nat) → iterNat (F 1) k x + 1 = 2 ^ k * (x + 1)
  | 0, x => by simp [iterNat]
  | k + 1, x => by
    simp only [iterNat, F_one_eq]
    have ih := iterNat_F_one_succ k x
    have hpow : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [Nat.pow_succ]; omega
    rw [hpow, Nat.mul_assoc]
    omega

theorem F_two_succ (x : Nat) : F (ofNat 2) x + 1 = 2 ^ (x + 1) * (x + 1) := by
  have h2 : ofNat 2 = (1 : E0) + 1 := Subtype.ext rfl
  rw [h2, F_add_one]
  exact iterNat_F_one_succ (x + 1) x

theorem H_omegaSq_succ (x : Nat) : H (omegaPow (ofNat 2)) x + 1 = 2 ^ (x + 1) * (x + 1) := by
  rw [H_omegaPow_eq_F, F_two_succ]

theorem sq_le_pow2 : ∀ x : Nat, 4 ≤ x → x ^ 2 ≤ 2 ^ x := by
  intro x hx
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hx
  clear hx
  induction d with
  | zero => decide
  | succ d ih =>
    have h1 : (4 + (d + 1)) ^ 2 ≤ 2 * (4 + d) ^ 2 := by
      simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul, Nat.mul_add, Nat.add_mul]
      omega
    have h2 : 2 * (4 + d) ^ 2 ≤ 2 ^ (4 + (d + 1)) := by
      have hp : 2 ^ (4 + (d + 1)) = 2 * 2 ^ (4 + d) := by
        rw [← Nat.add_assoc, Nat.pow_succ]; omega
      rw [hp]
      exact Nat.mul_le_mul_left 2 ih
    exact Nat.le_trans h1 h2

theorem F_two_ge_sq {x : Nat} (hx : 2 ≤ x) : x ^ 2 ≤ F (ofNat 2) x := by
  have h := F_two_succ x
  rcases Nat.lt_or_ge x 4 with hlt | hge
  · rcases (by omega : x = 2 ∨ x = 3) with rfl | rfl
    · have : 2 ^ 3 * 3 = 24 := by decide
      rw [this] at h; omega
    · have : 2 ^ 4 * 4 = 64 := by decide
      rw [this] at h; omega
  · have hpow : x ^ 2 ≤ 2 ^ x := sq_le_pow2 x hge
    have hpow2 : 2 * x ^ 2 ≤ 2 ^ (x + 1) * (x + 1) := by
      have hp : 2 ^ (x + 1) = 2 * 2 ^ x := by rw [Nat.pow_succ]; omega
      rw [hp]
      have hmul1 : 2 * x ^ 2 ≤ 2 * 2 ^ x := Nat.mul_le_mul_left 2 hpow
      have hmul2 : 2 * 2 ^ x ≤ (2 * 2 ^ x) * (x + 1) :=
        Nat.le_mul_of_pos_right (2 * 2 ^ x) (Nat.succ_pos x)
      exact Nat.le_trans hmul1 hmul2
    have hx2 : 1 ≤ x ^ 2 := by
      simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul]
      exact Nat.le_trans (by decide : 1 ≤ 4 * 4) (Nat.mul_le_mul hge hge)
    omega

theorem iterNat_F_two_ge_pow : (r : Nat) → {x : Nat} → 2 ≤ x →
    x ^ (2 ^ r) ≤ iterNat (F (ofNat 2)) r x
  | 0, x, _ => by simp [iterNat]
  | r + 1, x, hx => by
    have ih := iterNat_F_two_ge_pow r hx
    have h2_le : 2 ≤ iterNat (F (ofNat 2)) r x := by
      have hx1 : x ≤ x ^ (2 ^ r) := by
        have hpos : 1 ≤ 2 ^ r := Nat.one_le_pow r 2 (by decide)
        obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le hpos
        rw [hm, Nat.pow_add, Nat.pow_one]
        exact Nat.le_mul_of_pos_right x (Nat.one_le_pow m x (by omega))
      omega
    simp only [iterNat]
    have hsq := F_two_ge_sq h2_le
    have hpow_mul : (x ^ (2 ^ r)) ^ 2 ≤ (iterNat (F (ofNat 2)) r x) ^ 2 := by
      simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul]
      exact Nat.mul_le_mul ih ih
    have hexp : x ^ (2 ^ (r + 1)) = (x ^ (2 ^ r)) ^ 2 := by
      rw [Nat.pow_succ, ← Nat.pow_mul]
    rw [hexp]
    exact Nat.le_trans hpow_mul hsq

theorem iterNat_mono_step (a : E0) (x : Nat) :
    ∀ {k m : Nat}, k ≤ m → iterNat (F a) k x ≤ iterNat (F a) m x := by
  intro k m hle
  induction hle with
  | refl => exact Nat.le_refl _
  | @step s _ ih =>
    simp only [iterNat]
    exact Nat.le_trans ih (Nat.le_of_lt (lt_F_self a _))

theorem F_three_ge_pow {r x : Nat} (hx2 : 2 ≤ x) (hxr : r ≤ x + 1) :
    x ^ (2 ^ r) ≤ F (ofNat 3) x := by
  have h3 : ofNat 3 = ofNat 2 + 1 := rfl
  rw [h3, F_add_one]
  exact Nat.le_trans (iterNat_F_two_ge_pow r hx2) (iterNat_mono_step (ofNat 2) x hxr)

/-- Exponential bound `128 * (d + 1)^2 ≤ 2 ^ d` for `16 ≤ d`, used in Theorem 6.19. -/
theorem pow2_ge_128_sq : ∀ d : Nat, 16 ≤ d → 128 * (d + 1) ^ 2 ≤ 2 ^ d := by
  intro d hd
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hd
  clear hd
  induction k with
  | zero => decide
  | succ k ih =>
    have h1 : 128 * (16 + (k + 1) + 1) ^ 2 ≤ 2 * (128 * (16 + k + 1) ^ 2) := by
      simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul, Nat.mul_add, Nat.add_mul]
      omega
    have h2 : 2 * (128 * (16 + k + 1) ^ 2) ≤ 2 ^ (16 + (k + 1)) := by
      have hp : 2 ^ (16 + (k + 1)) = 2 * 2 ^ (16 + k) := by
        rw [← Nat.add_assoc, Nat.pow_succ]; omega
      rw [hp]
      exact Nat.mul_le_mul_left 2 ih
    exact Nat.le_trans h1 h2

end BeeperPA.Worm.OrdinalExtra




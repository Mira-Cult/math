import BuchholzOrdinals.Ordinal.Accessibility

/-!
# Parametric Weakened Comparison Order Theory (`LtK`, `LeK`)

Proves Buchholz (1987) §3 order properties generically for every `[BuchholzLicense]`:
1. Mutual eliminator `LtK.ind_both` and transitivity (`ltK_of_ltK_of_leK`,
   `ltK_of_leK_of_ltK`, `leK_trans`) over `[HydraRule]`.
2. Left-prefix monotonicity (`ltK_add_left`, `leK_add_left`) over `[HydraRule]` and
   positivity (`nil_ltK_of_nonempty`, `ltK_append_nonempty`) over `[BuchholzLicense]`.
3. Principal wrapper monotonicity (`ltK_D_mono`, `leK_D_mono`, `leK_dOm_zero`).
4. Numeric grade monotonicity (`dNat_ltK_succ`, `ltK_mono_k`, `leK_mono_k`).
5. `Ω`-bearing upward preservation (`hasOmega_of_ltK`, `hasOmega_of_leK`).
-/
set_option autoImplicit false

namespace BuchholzOrdinals.Ordinal

open PALogic.Spec
open BuchholzOrdinals

/-! ## 1. Mutual Eliminator, Nonemptiness & Transitivity -/

theorem LtK.ind_both [HydraRule] {k : Nat}
    {P Q : OT → OT → Prop}
    (hConst : ∀ {c a : OT}, (otDom a = .one ∨ otDom a = .fan2) →
      LeK k c (stepConstOT a) → Q c (stepConstOT a) → P c a)
    (hOmega : ∀ {c a : OT}, otDom a = .omega →
      LeK k c (stepOmegaOT (k - 1) a) → Q c (stepOmegaOT (k - 1) a) → P c a)
    (hTyped : ∀ {c a : OT} {u : Nat}, otDom a = .typed u →
      (∀ e : OT, (e ≠ [] ∨ subTypedOT [] a = []) → LeK k c (subTypedOT [.D (.fin u) e] a)) →
      (∀ e : OT, (e ≠ [] ∨ subTypedOT [] a = []) → Q c (subTypedOT [.D (.fin u) e] a)) → P c a)
    (hRefl : ∀ (a : OT), Q a a)
    (hLt : ∀ {c a : OT}, LtK k c a → P c a → Q c a) :
    (∀ {c a : OT}, LtK k c a → P c a) ∧ (∀ {c a : OT}, LeK k c a → Q c a) :=
  ⟨fun {c _} h =>
    LtK.rec (motive_1 := fun a _ => P c a) (motive_2 := fun a _ => Q c a)
      (fun hd hle ih => hConst hd hle ih)
      (fun hd hle ih => hOmega hd hle ih)
      (fun hd hall ih => hTyped hd hall ih)
      (hRefl c)
      (fun hlt ih => hLt hlt ih)
      h,
   fun {c _} h =>
    LeK.rec (motive_1 := fun a _ => P c a) (motive_2 := fun a _ => Q c a)
      (fun hd hle ih => hConst hd hle ih)
      (fun hd hle ih => hOmega hd hle ih)
      (fun hd hall ih => hTyped hd hall ih)
      (hRefl c)
      (fun hlt ih => hLt hlt ih)
      h⟩

theorem ltK_ne_nil [HydraRule] {k : Nat} {a b : OT} (h : LtK k a b) : b ≠ [] := by
  cases h with
  | stepConst hdom _ =>
    rcases hdom with hd | hd <;> exact ne_nil_of_otDom_ne_zero (by rw [hd]; decide)
  | stepOmega hdom _ =>
    exact ne_nil_of_otDom_ne_zero (by rw [hdom]; decide)
  | stepTyped hdom _ =>
    exact ne_nil_of_otDom_ne_zero (by rw [hdom]; intro hc; cases hc)

private theorem trans_both [HydraRule] (k : Nat) (a : OT) :
    (∀ {b c : OT}, LtK k b c → LeK k a b → LtK k a c) ∧
    (∀ {b c : OT}, LeK k b c → LeK k a b → LeK k a c) :=
  LtK.ind_both
    (P := fun b c => LeK k a b → LtK k a c)
    (Q := fun b c => LeK k a b → LeK k a c)
    (fun hdom _ ih hab => .stepConst hdom (ih hab))
    (fun hdom _ ih hab => .stepOmega hdom (ih hab))
    (fun hdom _ ih hab => .stepTyped hdom (fun e he => ih e he hab))
    (fun _ hab => hab)
    (fun _ ih hab => .lt (ih hab))

theorem ltK_of_leK_of_ltK [HydraRule] {k : Nat} {a b c : OT}
    (hab : LeK k a b) (hbc : LtK k b c) : LtK k a c :=
  (trans_both k a).1 hbc hab

theorem leK_trans [HydraRule] {k : Nat} {a b c : OT}
    (hab : LeK k a b) (hbc : LeK k b c) : LeK k a c :=
  (trans_both k a).2 hbc hab

theorem ltK_of_ltK_of_leK [HydraRule] {k : Nat} {a b c : OT}
    (hab : LtK k a b) (hbc : LeK k b c) : LtK k a c := by
  cases hbc with
  | refl => exact hab
  | lt hlt => exact ltK_of_leK_of_ltK (.lt hab) hlt

/-! ## 2. Left-Addition Monotonicity & Positivity -/

private theorem add_left_both [HydraRule] (k : Nat) (A : OT) :
    (∀ {b c : OT}, LtK k b c → LtK k (A ++ b) (A ++ c)) ∧
    (∀ {b c : OT}, LeK k b c → LeK k (A ++ b) (A ++ c)) :=
  LtK.ind_both
    (P := fun b c => LtK k (A ++ b) (A ++ c))
    (Q := fun b c => LeK k (A ++ b) (A ++ c))
    (fun {_ a} hdom _ ih => by
      have ha : a ≠ [] := by
        rcases hdom with hd | hd <;> exact ne_nil_of_otDom_ne_zero (by rw [hd]; decide)
      apply LtK.stepConst
      · rwa [otDom_append_of_ne_nil A ha]
      · rwa [stepConstOT_append_of_ne_nil A ha])
    (fun {_ a} hdom _ ih => by
      have ha : a ≠ [] := ne_nil_of_otDom_ne_zero (by rw [hdom]; decide)
      apply LtK.stepOmega
      · rwa [otDom_append_of_ne_nil A ha]
      · rwa [stepOmegaOT_append_of_ne_nil (k - 1) A ha])
    (fun {_ a u} hdom _ ih => by
      have ha : a ≠ [] := ne_nil_of_otDom_ne_zero (by rw [hdom]; intro hc; cases hc)
      apply LtK.stepTyped (u := u)
      · rwa [otDom_append_of_ne_nil A ha]
      · intro e he
        have he' : e ≠ [] ∨ subTypedOT [] a = [] := by
          rcases he with hne | hempty
          · exact .inl hne
          · rw [subTypedOT_append_of_ne_nil [] A ha, List.append_eq_nil_iff] at hempty
            exact .inr hempty.2
        rw [subTypedOT_append_of_ne_nil [.D (.fin u) e] A ha]
        exact ih e he')
    (fun _ => .refl _)
    (fun _ ih => .lt ih)

theorem ltK_add_left [HydraRule] {k : Nat} (A : OT) {b c : OT} (h : LtK k b c) :
    LtK k (A ++ b) (A ++ c) :=
  (add_left_both k A).1 h

theorem leK_add_left [HydraRule] {k : Nat} (A : OT) {b c : OT} (h : LeK k b c) :
    LeK k (A ++ b) (A ++ c) :=
  (add_left_both k A).2 h

theorem nil_leK_and_ltK [BuchholzLicense] (k : Nat) {b : OT} (hw : WOm b) :
    LeK k [] b ∧ (b ≠ [] → LtK k [] b) := by
  induction hw with
  | zero =>
    exact ⟨.refl [], fun h => False.elim (h rfl)⟩
  | stepConst hdom _ ih =>
    have hlt : LtK k [] _ := .stepConst hdom ih.1
    exact ⟨.lt hlt, fun _ => hlt⟩
  | stepOmega hdom _ ih =>
    have hlt : LtK k [] _ := .stepOmega hdom (ih (k - 1)).1
    exact ⟨.lt hlt, fun _ => hlt⟩
  | @stepTyped a u _ hdom _ ih =>
    have hlt : LtK k [] a :=
      .stepTyped hdom (fun e _ => (ih [.D (.fin u) e] (dNat_in_WFin u e)).1)
    exact ⟨.lt hlt, fun _ => hlt⟩

theorem nil_leK [BuchholzLicense] (k : Nat) (b : OT) : LeK k [] b :=
  (nil_leK_and_ltK k (ot_in_WOm b)).1

theorem nil_ltK_of_nonempty [BuchholzLicense] {k : Nat} {b : OT} (hb : b ≠ []) : LtK k [] b :=
  (nil_leK_and_ltK k (ot_in_WOm b)).2 hb

theorem ltK_append_nonempty [BuchholzLicense] {k : Nat} (A : OT) {b : OT} (hb : b ≠ []) :
    LtK k A (A ++ b) := by
  simpa using ltK_add_left A (nil_ltK_of_nonempty (k := k) hb)

/-! ## 3. Principal Wrapper Monotonicity (`D_v`) -/

private theorem D_mono_both [BuchholzLicense] (k : Nat) (v : Label) :
    (∀ {a b : OT}, LtK k a b → LtK k [.D v a] [.D v b]) ∧
    (∀ {a b : OT}, LeK k a b → LeK k [.D v a] [.D v b]) :=
  LtK.ind_both
    (P := fun a b => LtK k [.D v a] [.D v b])
    (Q := fun a b => LeK k [.D v a] [.D v b])
    (fun {a b} hdom _ ih => by
      cases b with
      | nil =>
        rcases hdom with hd | hd <;> cases hd
      | cons x xs =>
        rcases hdom with h1 | h2
        · -- `otDom (x :: xs) = .one`
          have hsc : stepConstOT (x :: xs) = dropLast (x :: xs) := stepConstOT_of_otDom_one h1
          have ih' : LeK k [.D v a] [.D v (dropLast (x :: xs))] := by
            rwa [hsc] at ih
          have hfan : LtK k [.D v (dropLast (x :: xs))]
              ([.D v (dropLast (x :: xs))] ++ [.D v (dropLast (x :: xs))]) :=
            ltK_append_nonempty [.D v (dropLast (x :: xs))] (by simp)
          apply LtK.stepConst (.inr (by simp [otDom, pDom, h1]))
          have hstep : stepConstOT [.D v (x :: xs)] =
              [.D v (dropLast (x :: xs))] ++ [.D v (dropLast (x :: xs))] := by
            simp [stepConstOT, pDom, stepConstP, h1]
          rw [hstep]
          exact leK_trans ih' (.lt hfan)
        · -- `otDom (x :: xs) = .fan2`
          apply LtK.stepConst (.inr (by simp [otDom, pDom, h2]))
          simpa [stepConstOT, pDom, stepConstP, h2] using ih)
    (fun {_ b} hdom _ ih => by
      cases b with
      | nil => cases hdom
      | cons x xs =>
        apply LtK.stepOmega (by simp [otDom, pDom, hdom])
        simpa [stepOmegaOT, stepOmegaP] using ih)
    (fun {_ b u} hdom _ ih => by
      cases b with
      | nil => cases hdom
      | cons x xs =>
        cases v with
        | fin v0 =>
          cases hv0 : HydraRule.captureFin v0 u with
          | true =>
            -- Capture (`captureFin v0 u = true`)
            apply LtK.stepConst (.inr (by simp [otDom, pDom, hdom, hv0]))
            let b0 := subTypedOT [] (x :: xs)
            let eStar : OT :=
              if HydraRule.bareKeepOne && b0.isEmpty then subTypedOT oneOT (x :: xs) else b0
            have heStar : eStar ≠ [] ∨ subTypedOT [] (x :: xs) = [] := by
              dsimp [eStar, b0]
              by_cases hb0 : (subTypedOT [] (x :: xs)).isEmpty = true
              · exact .inr (List.isEmpty_iff.mp hb0)
              · have hcond : (HydraRule.bareKeepOne && (subTypedOT [] (x :: xs)).isEmpty) = false := by
                  cases hbko : HydraRule.bareKeepOne <;> simp [hb0]
                simp [hcond]
                exact .inl (fun h => hb0 (List.isEmpty_iff.mpr h))
            have hstep : stepConstOT [.D (.fin v0) (x :: xs)] =
                [.D (.fin v0) (subTypedOT [.D (.fin u) eStar] (x :: xs))] := by
              dsimp [stepConstOT, pDom, stepConstP]
              simp only [hdom, hv0, ↓reduceIte]
              dsimp [b0, eStar]
              cases hcond : HydraRule.bareKeepOne && (subTypedOT [] (x :: xs)).isEmpty <;> simp
            rw [hstep]
            exact ih eStar heStar
          | false =>
            -- Finite pass-through (`captureFin v0 u = false`)
            apply LtK.stepTyped (u := u) (by simp [otDom, pDom, hdom, hv0])
            intro e he
            have he' : e ≠ [] := by
              rcases he with hne | hemp
              · exact hne
              · simp [subTypedOT, subTypedP] at hemp
            simpa [subTypedOT, subTypedP] using ih e (.inl he')
        | omega =>
          -- `Ω` pass-through
          apply LtK.stepTyped (u := u) (by simp [otDom, pDom, hdom])
          intro e he
          have he' : e ≠ [] := by
            rcases he with hne | hemp
            · exact hne
            · simp [subTypedOT, subTypedP] at hemp
          simpa [subTypedOT, subTypedP] using ih e (.inl he'))
    (fun _ => .refl _)
    (fun _ ih => .lt ih)

theorem ltK_D_mono [BuchholzLicense] {k : Nat} (v : Label) {a b : OT} (h : LtK k a b) :
    LtK k [.D v a] [.D v b] :=
  (D_mono_both k v).1 h

theorem leK_D_mono [BuchholzLicense] {k : Nat} (v : Label) {a b : OT} (h : LeK k a b) :
    LeK k [.D v a] [.D v b] :=
  (D_mono_both k v).2 h

theorem leK_dOm_zero [BuchholzLicense] (k : Nat) (X : OT) : LeK k (dOm []) (dOm X) :=
  leK_D_mono .omega (nil_leK k X)

/-! ## 4. Grade Monotonicity & Monotonicity in `k` -/

theorem dNat_ltK_succ [BuchholzLicense] (k j : Nat) : LtK k (dNat j []) (dNat (j + 1) []) := by
  apply LtK.stepTyped (u := j) rfl
  intro e _
  simpa [dNat, subTypedOT, subTypedP] using leK_D_mono (.fin j) (nil_leK k e)

theorem dNat_leK_mono [BuchholzLicense] {k j1 j2 : Nat} (hj : j1 ≤ j2) :
    LeK k (dNat j1 []) (dNat j2 []) := by
  induction j2 with
  | zero =>
    have : j1 = 0 := Nat.eq_zero_of_le_zero hj
    subst this
    exact .refl _
  | succ j2 ih =>
    by_cases h : j1 = j2 + 1
    · subst h
      exact .refl _
    · have hj' : j1 ≤ j2 := by omega
      exact leK_trans (ih hj') (.lt (dNat_ltK_succ k j2))

mutual
theorem stepOmegaP_leK_mono [BuchholzLicense] {k m1 m2 : Nat} (hm : m1 ≤ m2) :
    (p : PTerm) → LeK k (stepOmegaP m1 p) (stepOmegaP m2 p)
  | .D _ [] => dNat_leK_mono hm
  | .D v (x :: xs) =>
    leK_D_mono v (stepOmegaOT_leK_mono hm (x :: xs))

theorem stepOmegaOT_leK_mono [BuchholzLicense] {k m1 m2 : Nat} (hm : m1 ≤ m2) :
    (a : OT) → LeK k (stepOmegaOT m1 a) (stepOmegaOT m2 a)
  | [] => .refl []
  | [x] => stepOmegaP_leK_mono hm x
  | x :: y :: ys =>
    leK_add_left [x] (stepOmegaOT_leK_mono hm (y :: ys))
end

private theorem mono_k_both [BuchholzLicense] {k1 k2 : Nat} (hk : k1 ≤ k2) :
    (∀ {a b : OT}, LtK k1 a b → LtK k2 a b) ∧
    (∀ {a b : OT}, LeK k1 a b → LeK k2 a b) :=
  LtK.ind_both
    (P := fun a b => LtK k2 a b)
    (Q := fun a b => LeK k2 a b)
    (fun hdom _ ih => .stepConst hdom ih)
    (fun {_ b} hdom _ ih =>
      .stepOmega hdom <| leK_trans ih (stepOmegaOT_leK_mono (by omega) b))
    (fun hdom _ ih => .stepTyped hdom (fun e he => ih e he))
    (fun _ => .refl _)
    (fun _ ih => .lt ih)

theorem ltK_mono_k [BuchholzLicense] {k1 k2 : Nat} {a b : OT}
    (hk : k1 ≤ k2) (h : LtK k1 a b) : LtK k2 a b :=
  (mono_k_both hk).1 h

theorem leK_mono_k [BuchholzLicense] {k1 k2 : Nat} {a b : OT}
    (hk : k1 ≤ k2) (h : LeK k1 a b) : LeK k2 a b :=
  (mono_k_both hk).2 h

/-! ## 5. `Ω`-Bearing Upward Preservation (`HasOmega`) -/

theorem hasOmegaOT_cons_false {x : PTerm} {xs : OT} :
    hasOmegaOT (x :: xs) = false ↔ hasOmegaP x = false ∧ hasOmegaOT xs = false := by
  dsimp [hasOmegaOT]
  exact Bool.or_eq_false_iff

theorem hasOmegaOT_append (a b : OT) :
    hasOmegaOT (a ++ b) = (hasOmegaOT a || hasOmegaOT b) := by
  induction a with
  | nil => simp [hasOmegaOT]
  | cons x xs ih =>
    simp [List.cons_append, hasOmegaOT, ih, Bool.or_assoc]

theorem hasOmegaOT_dropLast_false {b : OT} (hb : hasOmegaOT b = false) :
    hasOmegaOT (dropLast b) = false := by
  induction b with
  | nil => rfl
  | cons x xs ih =>
    rw [hasOmegaOT_cons_false] at hb
    cases xs with
    | nil => rfl
    | cons y ys =>
      dsimp [dropLast]
      rw [hasOmegaOT_cons_false]
      exact ⟨hb.1, ih hb.2⟩

mutual
theorem hasOmegaP_subTyped_false {z : OT} (hz : hasOmegaOT z = false) :
    (p : PTerm) → hasOmegaP p = false → hasOmegaOT (subTypedP z p) = false
  | .D .omega _, hp => by simp [hasOmegaP] at hp
  | .D (.fin _) [], _ => hz
  | .D (.fin _) (x :: xs), hp => by
    dsimp [hasOmegaP] at hp
    dsimp [subTypedP, hasOmegaOT, hasOmegaP]
    rw [Bool.or_false]
    exact hasOmegaOT_subTyped_false hz (x :: xs) hp

theorem hasOmegaOT_subTyped_false {z : OT} (hz : hasOmegaOT z = false) :
    (b : OT) → hasOmegaOT b = false → hasOmegaOT (subTypedOT z b) = false
  | [], _ => rfl
  | [x], hb => by
    rw [hasOmegaOT_cons_false] at hb
    exact hasOmegaP_subTyped_false hz x hb.1
  | x :: y :: ys, hb => by
    rw [hasOmegaOT_cons_false] at hb
    dsimp [subTypedOT]
    rw [hasOmegaOT_cons_false]
    exact ⟨hb.1, hasOmegaOT_subTyped_false hz (y :: ys) hb.2⟩
end

mutual
theorem hasOmegaP_stepConst_false [HydraRule] :
    (p : PTerm) → hasOmegaP p = false → hasOmegaOT (stepConstP p) = false
  | .D .omega _, hp => by simp [hasOmegaP] at hp
  | .D (.fin _) [], _ => rfl
  | .D (.fin v0) (x :: xs), hp => by
    dsimp [hasOmegaP] at hp
    dsimp [stepConstP]
    cases hd : otDom (x :: xs) with
    | zero =>
      dsimp [hasOmegaOT, hasOmegaP]
      rw [Bool.or_false]
      exact hp
    | one =>
      have hd0 : hasOmegaOT (dropLast (x :: xs)) = false := hasOmegaOT_dropLast_false hp
      dsimp [hasOmegaOT, hasOmegaP]
      simp [hd0]
    | fan2 =>
      dsimp [hasOmegaOT, hasOmegaP]
      rw [Bool.or_false]
      exact hasOmegaOT_stepConst_false (x :: xs) hp
    | omega =>
      dsimp [hasOmegaOT, hasOmegaP]
      rw [Bool.or_false]
      exact hp
    | typed u =>
      have hb0 : hasOmegaOT (subTypedOT [] (x :: xs)) = false :=
        hasOmegaOT_subTyped_false rfl (x :: xs) hp
      have hb1 : hasOmegaOT (subTypedOT oneOT (x :: xs)) = false :=
        hasOmegaOT_subTyped_false rfl (x :: xs) hp
      let z : OT :=
        if HydraRule.bareKeepOne && (subTypedOT [] (x :: xs)).isEmpty then
          [.D (.fin u) (subTypedOT oneOT (x :: xs))]
        else [.D (.fin u) (subTypedOT [] (x :: xs))]
      have hz : hasOmegaOT z = false := by
        dsimp [z]
        cases hcond : HydraRule.bareKeepOne && (subTypedOT [] (x :: xs)).isEmpty <;>
          simp [hasOmegaOT, hasOmegaP, hb0, hb1]
      change hasOmegaOT [.D (.fin v0) (subTypedOT z (x :: xs))] = false
      dsimp [hasOmegaOT, hasOmegaP]
      rw [Bool.or_false]
      exact hasOmegaOT_subTyped_false hz (x :: xs) hp

theorem hasOmegaOT_stepConst_false [HydraRule] :
    (b : OT) → hasOmegaOT b = false → hasOmegaOT (stepConstOT b) = false
  | [], _ => rfl
  | [x], hb => by
    rw [hasOmegaOT_cons_false] at hb
    dsimp [stepConstOT]
    split
    · rfl
    · exact hasOmegaP_stepConst_false x hb.1
  | x :: y :: ys, hb => by
    rw [hasOmegaOT_cons_false] at hb
    dsimp [stepConstOT]
    rw [hasOmegaOT_cons_false]
    exact ⟨hb.1, hasOmegaOT_stepConst_false (y :: ys) hb.2⟩
end

mutual
theorem hasOmegaP_not_dom_omega [HydraRule] :
    (p : PTerm) → hasOmegaP p = false → pDom p ≠ .omega
  | .D .omega _, hp => by simp [hasOmegaP] at hp
  | .D (.fin n) [], _ => by cases n <;> simp [pDom]
  | .D (.fin v0) (x :: xs), hp => by
    dsimp [hasOmegaP] at hp
    have hno : otDom (x :: xs) ≠ .omega := hasOmegaOT_not_dom_omega (x :: xs) hp
    simp only [pDom]
    cases hd : otDom (x :: xs) with
    | zero => simp
    | one => simp
    | fan2 => simp
    | omega => exact False.elim (hno hd)
    | typed u => cases hcap : HydraRule.captureFin v0 u <;> simp [hcap]

theorem hasOmegaOT_not_dom_omega [HydraRule] :
    (b : OT) → hasOmegaOT b = false → otDom b ≠ .omega
  | [], _ => by simp [otDom]
  | [x], hb => by
    rw [hasOmegaOT_cons_false] at hb
    exact hasOmegaP_not_dom_omega x hb.1
  | _ :: y :: ys, hb => by
    rw [hasOmegaOT_cons_false] at hb
    exact hasOmegaOT_not_dom_omega (y :: ys) hb.2
end

private theorem hasOmegaFalse_both [HydraRule] (k : Nat) :
    (∀ {a b : OT}, LtK k a b → hasOmegaOT b = false → hasOmegaOT a = false) ∧
    (∀ {a b : OT}, LeK k a b → hasOmegaOT b = false → hasOmegaOT a = false) :=
  LtK.ind_both
    (P := fun a b => hasOmegaOT b = false → hasOmegaOT a = false)
    (Q := fun a b => hasOmegaOT b = false → hasOmegaOT a = false)
    (fun _ _ ih hb => ih (hasOmegaOT_stepConst_false _ hb))
    (fun hdom _ _ hb => False.elim (hasOmegaOT_not_dom_omega _ hb hdom))
    (fun {_ b u} _ _ ih hb =>
      ih oneOT (.inl (by decide))
        (hasOmegaOT_subTyped_false (z := [.D (.fin u) oneOT]) rfl b hb))
    (fun _ hb => hb)
    (fun _ ih hb => ih hb)

theorem hasOmega_of_ltK [HydraRule] {k : Nat} {a b : OT}
    (hab : LtK k a b) (ha : HasOmega a) : HasOmega b := by
  unfold HasOmega at ha ⊢
  cases hb : hasOmegaOT b with
  | false =>
    have := (hasOmegaFalse_both k).1 hab hb
    rw [ha] at this
    cases this
  | true => rfl

theorem hasOmega_of_leK [HydraRule] {k : Nat} {a b : OT}
    (hab : LeK k a b) (ha : HasOmega a) : HasOmega b := by
  unfold HasOmega at ha ⊢
  cases hb : hasOmegaOT b with
  | false =>
    have := (hasOmegaFalse_both k).2 hab hb
    rw [ha] at this
    cases this
  | true => rfl

end BuchholzOrdinals.Ordinal

import BuchholzOrdinals.Ordinal.Padding

/-!
# Parametric Final-Age Function `R_a(x)`, Complete `OrdRules` Bundle, & Tower Growth Domination

Proves Buchholz (1987) §4.6–4.8 collapsing domain laws and arithmetic growth laws for the
operational Hydra final-age function `R` generically over every `[BuchholzLicense]`,
assembles `ordRules [BuchholzLicense] : OrdRules`, and establishes tower domination over
arbitrary fixed-rank proof bounds `R (cTower r)`:
1. Unfolding equations `R_eq`, `R_zero`, `R_stepConst`, `R_stepOmega`.
2. Lower bounds `R_ge_self`, `R_pos_omega`, composition `R_append`, `R_d0_succ`,
   `R_d0_succ2_ge`, `R_d0_typed_capture`, even-grade collapsing/pass-through laws
   (`pDom_even_pass`, `pDom_even_capture`, `stepConstP_even_nonbare`), and simultaneous
   monotonicity `R_mono_arg` / `R_mono_leK`.
3. `ordRules [BuchholzLicense] : OrdRules`.
4. Linear-doubling (`2 * y + 2 ≤ R (cTower 1) y`), exponential lower bounds
   (`1 + 2^i ≤ R (cTower i) 1`), and iterated composition domination over
   `g x := R (cTower r) (max K (2 * x + 4))`.
-/
set_option autoImplicit false

namespace BuchholzOrdinals.Ordinal

open PALogic.Spec
open BuchholzOrdinals

/-! ## 1. Unfolding Equations for `R` -/

theorem R_eq_finalAge [BuchholzLicense] (a : OT) (x : Nat) :
    R a x = finalAge a (acc_T0Rel a) x := by
  unfold R
  rw [dite_eq_left (acc_T0Rel a)]

theorem R_eq [BuchholzLicense] (a : OT) (x : Nat) :
    R a x =
      if otDom a = .one ∨ otDom a = .fan2 then
        R (stepConstOT a) x
      else if otDom a = .omega then
        R (stepOmegaOT (x - 1) a) (x + 1)
      else
        x := by
  rw [R_eq_finalAge, finalAge_eq]
  by_cases h1 : otDom a = .one ∨ otDom a = .fan2
  · rw [dite_eq_left h1, ite_eq_left h1, R_eq_finalAge]
  · rw [dite_eq_right h1, ite_eq_right h1]
    by_cases h2 : otDom a = .omega
    · rw [dite_eq_left h2, ite_eq_left h2, R_eq_finalAge]
    · rw [dite_eq_right h2, ite_eq_right h2]

theorem R_zero [BuchholzLicense] (x : Nat) : R [] x = x := by
  rw [R_eq]
  simp [otDom]

theorem R_stepConst [BuchholzLicense] {a : OT}
    (h : otDom a = .one ∨ otDom a = .fan2) (x : Nat) :
    R a x = R (stepConstOT a) x := by
  rw [R_eq, ite_eq_left h]

theorem R_stepOmega [BuchholzLicense] {a : OT} (h : otDom a = .omega) (x : Nat) :
    R a x = R (stepOmegaOT (x - 1) a) (x + 1) := by
  have h1 : ¬ (otDom a = .one ∨ otDom a = .fan2) := by
    rw [h]
    rintro (hc | hc) <;> cases hc
  rw [R_eq, ite_eq_right h1, ite_eq_left h]

/-! ## 2. Positivity & `Ω`-Bearing Step Invariance -/

private theorem R_ge_self_acc [BuchholzLicense] (a : OT) (hacc : Acc T0Rel a) :
    ∀ (x : Nat), x ≤ R a x :=
  @Acc.rec OT T0Rel (fun a _ => ∀ x : Nat, x ≤ R a x)
    (fun a _ ih x => by
      by_cases h1 : otDom a = .one ∨ otDom a = .fan2
      · rw [R_stepConst h1]
        exact ih (stepConstOT a) (.inl ⟨h1, rfl⟩) x
      · by_cases h2 : otDom a = .omega
        · rw [R_stepOmega h2]
          exact Nat.le_trans (Nat.le_succ x)
            (ih (stepOmegaOT (x - 1) a) (.inr ⟨h2, x - 1, rfl⟩) (x + 1))
        · rw [R_eq, ite_eq_right h1, ite_eq_right h2]
          exact Nat.le_refl x)
    a hacc

theorem R_ge_self [BuchholzLicense] {a : OT} (x : Nat) (_ : InT0 a) : x ≤ R a x :=
  R_ge_self_acc a (acc_T0Rel a) x

theorem R_ge_self_all [BuchholzLicense] (a : OT) (x : Nat) : x ≤ R a x :=
  R_ge_self_acc a (acc_T0Rel a) x

mutual
theorem hasOmegaP_subTyped_true [HydraRule] {z : OT} {u : Nat} :
    (p : PTerm) → pDom p = .typed u → hasOmegaP p = true → hasOmegaOT (subTypedP z p) = true
  | .D .omega [], hdom, _ => by simp [pDom] at hdom
  | .D (.fin _) [], _, hp => by simp [hasOmegaP, hasOmegaOT] at hp
  | .D .omega (x :: xs), _, _ => by
    simp [subTypedP, hasOmegaOT, hasOmegaP]
  | .D (.fin v0) (x :: xs), hdom, hp => by
    dsimp [hasOmegaP] at hp
    have hd : otDom (x :: xs) = .typed u := by
      simp only [pDom] at hdom
      cases hdx : otDom (x :: xs) with
      | zero => rw [hdx] at hdom; cases hdom
      | one => rw [hdx] at hdom; cases hdom
      | fan2 => rw [hdx] at hdom; cases hdom
      | omega => rw [hdx] at hdom; cases hdom
      | typed u' =>
        rw [hdx] at hdom
        cases hv : HydraRule.captureFin v0 u'
        · simp [hv] at hdom
          subst hdom
          rfl
        · simp [hv] at hdom
    dsimp [subTypedP, hasOmegaOT, hasOmegaP]
    rw [Bool.or_false]
    exact hasOmegaOT_subTyped_true (z := z) (x :: xs) hd hp

theorem hasOmegaOT_subTyped_true [HydraRule] {z : OT} {u : Nat} :
    (b : OT) → otDom b = .typed u → hasOmegaOT b = true → hasOmegaOT (subTypedOT z b) = true
  | [], hdom, _ => by cases hdom
  | [x], hdom, hb => by
    dsimp [otDom] at hdom
    simp only [hasOmegaOT, Bool.or_false] at hb
    exact hasOmegaP_subTyped_true x hdom hb
  | x :: y :: ys, hdom, hb => by
    dsimp [otDom] at hdom
    dsimp [subTypedOT]
    change (hasOmegaP x || hasOmegaOT (y :: ys)) = true at hb
    change (hasOmegaP x || hasOmegaOT (subTypedOT z (y :: ys))) = true
    cases hx : hasOmegaP x
    · simp only [hx, Bool.false_or] at hb ⊢
      exact hasOmegaOT_subTyped_true (y :: ys) hdom hb
    · simp
end

mutual
theorem hasOmegaP_stepConst_true [HydraRule] :
    (p : PTerm) → pDom p = .fan2 → hasOmegaP p = true → hasOmegaOT (stepConstP p) = true
  | .D v [], hdom, _ => by
    cases v with
    | fin n => cases n <;> simp [pDom] at hdom
    | omega => simp [pDom] at hdom
  | .D .omega (x :: xs), _, _ => by
    dsimp [stepConstP]
    cases hd : otDom (x :: xs) <;> simp [hasOmegaOT, hasOmegaP]
  | .D (.fin v0) (x :: xs), hdom, hp => by
    dsimp [hasOmegaP] at hp
    dsimp [stepConstP]
    have hne0 : otDom (x :: xs) ≠ .zero := otDom_cons_ne_zero x xs
    cases hd : otDom (x :: xs) with
    | zero => exact False.elim (hne0 hd)
    | one =>
      have hbeq : x :: xs = dropLast (x :: xs) ++ oneOT :=
        eq_dropLast_append_oneOT_of_otDom_one hd
      have hdl : hasOmegaOT (dropLast (x :: xs)) = true := by
        rw [hbeq, hasOmegaOT_append] at hp
        simpa [oneOT, hasOmegaOT, hasOmegaP] using hp
      simp [hasOmegaOT, hasOmegaP, hdl]
    | fan2 =>
      dsimp [hasOmegaOT, hasOmegaP]
      rw [Bool.or_false]
      exact hasOmegaOT_stepConst_true_fan2 (x :: xs) hd hp
    | omega =>
      simp [pDom, hd] at hdom
    | typed u =>
      let z : OT :=
        if HydraRule.bareKeepOne && (subTypedOT [] (x :: xs)).isEmpty then
          [.D (.fin u) (subTypedOT oneOT (x :: xs))]
        else [.D (.fin u) (subTypedOT [] (x :: xs))]
      change hasOmegaOT [PTerm.D (.fin v0) (subTypedOT z (x :: xs))] = true
      dsimp [hasOmegaOT, hasOmegaP]
      rw [Bool.or_false]
      exact hasOmegaOT_subTyped_true (x :: xs) hd hp

theorem hasOmegaOT_stepConst_true_fan2 [HydraRule] :
    (b : OT) → otDom b = .fan2 → hasOmegaOT b = true → hasOmegaOT (stepConstOT b) = true
  | [], hdom, _ => by cases hdom
  | [x], hdom, hb => by
    dsimp [otDom] at hdom
    simp only [hasOmegaOT, Bool.or_false] at hb
    have hsc : stepConstOT [x] = stepConstP x := by
      dsimp [stepConstOT]
      rw [hdom]
    rw [hsc]
    exact hasOmegaP_stepConst_true x hdom hb
  | x :: y :: ys, hdom, hb => by
    dsimp [otDom] at hdom
    dsimp [stepConstOT]
    change (hasOmegaP x || hasOmegaOT (y :: ys)) = true at hb
    change (hasOmegaP x || hasOmegaOT (stepConstOT (y :: ys))) = true
    cases hx : hasOmegaP x
    · simp only [hx, Bool.false_or] at hb ⊢
      exact hasOmegaOT_stepConst_true_fan2 (y :: ys) hdom hb
    · simp
end

theorem hasOmega_stepConst [HydraRule] {a : OT} (hdom : otDom a = .one ∨ otDom a = .fan2)
    (ha : HasOmega a) : HasOmega (stepConstOT a) := by
  unfold HasOmega at ha ⊢
  rcases hdom with h1 | h2
  · rw [stepConstOT_of_otDom_one h1]
    have haeq : a = dropLast a ++ oneOT := eq_dropLast_append_oneOT_of_otDom_one h1
    rw [haeq, hasOmegaOT_append] at ha
    simpa [oneOT, hasOmegaOT, hasOmegaP] using ha
  · exact hasOmegaOT_stepConst_true_fan2 a h2 ha

private theorem R_pos_omega_acc [BuchholzLicense] (a : OT) (hacc : Acc T0Rel a) :
    ∀ (x : Nat), InT0 a → HasOmega a → x + 1 ≤ R a x :=
  @Acc.rec OT T0Rel (fun a _ => ∀ (x : Nat), InT0 a → HasOmega a → x + 1 ≤ R a x)
    (fun a _ ih x ha hom => by
      by_cases h1 : otDom a = .one ∨ otDom a = .fan2
      · rw [R_stepConst h1]
        exact ih (stepConstOT a) (.inl ⟨h1, rfl⟩) x
          (InT0_stepConst ha) (hasOmega_stepConst h1 hom)
      · by_cases h2 : otDom a = .omega
        · rw [R_stepOmega h2]
          exact R_ge_self_all (stepOmegaOT (x - 1) a) (x + 1)
        · cases hd : otDom a with
          | zero =>
            have ha0 : a = [] := (otDom_eq_zero_iff a).mp hd
            subst ha0
            cases hom
          | one => exact False.elim (h1 (.inl hd))
          | fan2 => exact False.elim (h1 (.inr hd))
          | omega => exact False.elim (h2 hd)
          | typed u => exact False.elim (InT0_not_typed ha u hd))
    a hacc

theorem R_pos_omega [BuchholzLicense] {a : OT} (x : Nat) (ha : InT0 a) (hom : HasOmega a) :
    x + 1 ≤ R a x :=
  R_pos_omega_acc a (acc_T0Rel a) x ha hom

/-! ## 3. Simultaneous Argument & Order Monotonicity of `R` -/

private theorem R_mono_combined_acc [BuchholzLicense] (b : OT) (hacc : Acc T0Rel b) :
    ∀ {a : OT} {k x y : Nat},
      InT0 a → InT0 b → 1 ≤ k → k ≤ x → x ≤ y → LeK k a b → R a x ≤ R b y :=
  @Acc.rec OT T0Rel
    (fun b _ => ∀ {a : OT} {k x y : Nat},
      InT0 a → InT0 b → 1 ≤ k → k ≤ x → x ≤ y → LeK k a b → R a x ≤ R b y)
    (fun b _ ih {a k x y} ha hb hk hkx hxy hab => by
      cases hab with
      | refl =>
        by_cases h1 : otDom b = .one ∨ otDom b = .fan2
        · rw [R_stepConst h1 x, R_stepConst h1 y]
          have hb' : InT0 (stepConstOT b) := InT0_stepConst hb
          exact ih (stepConstOT b) (.inl ⟨h1, rfl⟩) hb' hb' hk hkx hxy (.refl _)
        · by_cases h2 : otDom b = .omega
          · rw [R_stepOmega h2 x, R_stepOmega h2 y]
            have ha' : InT0 (stepOmegaOT (x - 1) b) := InT0_stepOmega hb h2 (x - 1)
            have hb' : InT0 (stepOmegaOT (y - 1) b) := InT0_stepOmega hb h2 (y - 1)
            have hle : LeK (x + 1) (stepOmegaOT (x - 1) b) (stepOmegaOT (y - 1) b) :=
              stepOmegaOT_leK_mono (by omega) b
            exact ih (stepOmegaOT (y - 1) b) (.inr ⟨h2, y - 1, rfl⟩)
              ha' hb' (by omega) (Nat.le_refl _) (by omega) hle
          · rw [R_eq b x, ite_eq_right h1, ite_eq_right h2, R_eq b y, ite_eq_right h1, ite_eq_right h2]
            exact hxy
      | lt hlt =>
        cases hlt with
        | stepConst hdom hle =>
          rw [R_stepConst hdom y]
          exact ih (stepConstOT b) (.inl ⟨hdom, rfl⟩)
            ha (InT0_stepConst hb) hk hkx hxy hle
        | stepOmega hdom hle =>
          rw [R_stepOmega hdom y]
          have hb' : InT0 (stepOmegaOT (y - 1) b) := InT0_stepOmega hb hdom (y - 1)
          have hstep : LeK k (stepOmegaOT (k - 1) b) (stepOmegaOT (y - 1) b) :=
            stepOmegaOT_leK_mono (by omega) b
          exact ih (stepOmegaOT (y - 1) b) (.inr ⟨hdom, y - 1, rfl⟩)
            ha hb' hk hkx (by omega) (leK_trans hle hstep)
        | stepTyped hdom _ =>
          exact False.elim (InT0_not_typed hb _ hdom))
    b hacc

theorem R_mono_arg [BuchholzLicense] {a : OT} {x y : Nat}
    (ha : InT0 a) (hx : 1 ≤ x) (hxy : x ≤ y) :
    R a x ≤ R a y :=
  R_mono_combined_acc a (acc_T0Rel a) ha ha hx (Nat.le_refl x) hxy (.refl a)

theorem R_mono_leK [BuchholzLicense] {a b : OT} {k x : Nat}
    (ha : InT0 a) (hb : InT0 b) (hk : 1 ≤ k) (hkx : k ≤ x) (hab : LeK k a b) :
    R a x ≤ R b x :=
  R_mono_combined_acc b (acc_T0Rel b) ha hb hk hkx (Nat.le_refl x) hab

/-! ## 4. Composition, Even-Grade Collapsing Laws, & `D_0` Reduction Identities -/

theorem pDom_even_pass [BuchholzLicense] {j i : Nat} {a : OT}
    (ha : a ≠ []) (hdom : otDom a = .typed (2 * i)) (hij : i < j) :
    pDom (.D (.fin (2 * j)) a) = .typed (2 * i) := by
  cases a with
  | nil => exact False.elim (ha rfl)
  | cons x xs =>
    have hcap : HydraRule.captureFin (2 * j) (2 * i) = false :=
      captureFin_even_of_lt hij
    simp [pDom, hdom, hcap]

theorem pDom_even_capture [BuchholzLicense] {j i : Nat} {a : OT}
    (ha : a ≠ []) (hdom : otDom a = .typed (2 * i)) (hji : j ≤ i) :
    pDom (.D (.fin (2 * j)) a) = .fan2 := by
  cases a with
  | nil => exact False.elim (ha rfl)
  | cons x xs =>
    have hcap : HydraRule.captureFin (2 * j) (2 * i) = true :=
      captureFin_even_of_le hji
    simp [pDom, hdom, hcap]

theorem stepConstP_even_nonbare [BuchholzLicense] {j i : Nat} {a : OT}
    (ha : a ≠ []) (hdom : otDom a = .typed (2 * i)) (hji : j ≤ i)
    (hne : subTypedOT [] a ≠ []) :
    stepConstOT [.D (.fin (2 * j)) a] =
      [.D (.fin (2 * j)) (subTypedOT [.D (.fin (2 * i)) (subTypedOT [] a)] a)] := by
  have hfan : pDom (.D (.fin (2 * j)) a) = .fan2 :=
    pDom_even_capture ha hdom hji
  cases a with
  | nil => exact False.elim (ha rfl)
  | cons x xs =>
    have hisEmpty : (subTypedOT [] (x :: xs)).isEmpty = false := by
      cases hsub : (subTypedOT [] (x :: xs)).isEmpty
      · rfl
      · exact False.elim (hne (List.isEmpty_iff.mp hsub))
    have hcond : (HydraRule.bareKeepOne && (subTypedOT [] (x :: xs)).isEmpty) = false := by
      simp [hisEmpty]
    simp [stepConstOT, hfan, stepConstP, hdom, hcond]

private theorem R_append_acc [BuchholzLicense] (a b : OT) (hacc : Acc T0Rel b) :
    ∀ (x : Nat), InT0 b → R (a ++ b) x = R a (R b x) :=
  @Acc.rec OT T0Rel (fun b _ => ∀ (x : Nat), InT0 b → R (a ++ b) x = R a (R b x))
    (fun b _ ih x hb => by
      cases hd : otDom b with
      | zero =>
        have hb0 : b = [] := (otDom_eq_zero_iff b).mp hd
        subst hb0
        rw [List.append_nil, R_zero]
      | one =>
        have hbne : b ≠ [] := ne_nil_of_otDom_ne_zero (by rw [hd]; decide)
        rw [R_stepConst (.inl (by rwa [otDom_append_of_ne_nil a hbne])),
            stepConstOT_append_of_ne_nil a hbne,
            R_stepConst (.inl hd)]
        exact ih (stepConstOT b) (.inl ⟨.inl hd, rfl⟩) x (InT0_stepConst hb)
      | fan2 =>
        have hbne : b ≠ [] := ne_nil_of_otDom_ne_zero (by rw [hd]; decide)
        rw [R_stepConst (.inr (by rwa [otDom_append_of_ne_nil a hbne])),
            stepConstOT_append_of_ne_nil a hbne,
            R_stepConst (.inr hd)]
        exact ih (stepConstOT b) (.inl ⟨.inr hd, rfl⟩) x (InT0_stepConst hb)
      | omega =>
        have hbne : b ≠ [] := ne_nil_of_otDom_ne_zero (by rw [hd]; decide)
        rw [R_stepOmega (by rwa [otDom_append_of_ne_nil a hbne]),
            stepOmegaOT_append_of_ne_nil (x - 1) a hbne,
            R_stepOmega hd]
        exact ih (stepOmegaOT (x - 1) b) (.inr ⟨hd, x - 1, rfl⟩) (x + 1)
          (InT0_stepOmega hb hd (x - 1))
      | typed u =>
        exact False.elim (InT0_not_typed hb u hd))
    b hacc

theorem R_append [BuchholzLicense] {a b : OT} (x : Nat) (_ : InT0 a) (hb : InT0 b) :
    R (a ++ b) x = R a (R b x) :=
  R_append_acc a b (acc_T0Rel b) x hb

theorem R_d0_succ [BuchholzLicense] (b : OT) (x : Nat) :
    R [.D (.fin 0) (b ++ oneOT)] x = R [.D (.fin 0) b] (R [.D (.fin 0) b] x) := by
  have hb1ne : b ++ oneOT ≠ [] := by simp [oneOT]
  have hb1dom : otDom (b ++ oneOT) = .one := otDom_append_oneOT b
  have hdl : dropLast (b ++ oneOT) = b := dropLast_concat b (.D (.fin 0) [])
  cases hcons : b ++ oneOT with
  | nil => exact False.elim (hb1ne hcons)
  | cons y ys =>
    rw [hcons] at hb1dom hdl
    rw [R_stepConst (.inr (by simp [otDom, pDom, hb1dom]))]
    have hstep : stepConstOT [.D (.fin 0) (y :: ys)] =
        [.D (.fin 0) b] ++ [.D (.fin 0) b] := by
      simp [stepConstOT, pDom, stepConstP, hb1dom, hdl]
    rw [hstep]
    exact R_append x (InT0_d0 b) (InT0_d0 b)

theorem R_d0_succ2_ge [BuchholzLicense] {b : OT} (x : Nat) (hom : HasOmega b) :
    R [.D (.fin 0) b] x + 3 ≤ R [.D (.fin 0) (b ++ twoOT)] x := by
  have htwo : b ++ twoOT = (b ++ oneOT) ++ oneOT := by
    simp [twoOT, oneOT, List.append_assoc]
  rw [htwo, R_d0_succ (b ++ oneOT) x, R_d0_succ b _, R_d0_succ b x]
  have hdom : HasOmega [.D (.fin 0) b] := by
    unfold HasOmega at hom ⊢
    simp [hasOmegaOT, hasOmegaP, hom]
  have hd0 : InT0 [.D (.fin 0) b] := InT0_d0 b
  have h1 := R_pos_omega (R [.D (.fin 0) b] x) hd0 hdom
  have h2 := R_pos_omega (R [.D (.fin 0) b] (R [.D (.fin 0) b] x)) hd0 hdom
  have h3 := R_pos_omega (R [.D (.fin 0) b] (R [.D (.fin 0) b] (R [.D (.fin 0) b] x))) hd0 hdom
  omega

theorem R_d0_typed_capture [BuchholzLicense] {a : OT} {u : Nat} (x : Nat)
    (hdom : otDom a = .typed u) (hb0 : subTypedOT [] a ≠ []) :
    R [.D (.fin 0) a] x =
      R [.D (.fin 0) (subTypedOT [.D (.fin u) (subTypedOT [] a)] a)] x := by
  cases a with
  | nil => cases hdom
  | cons y ys =>
    have hcap0 : HydraRule.captureFin 0 u = true := captureFin_zero u
    have hempty : (subTypedOT [] (y :: ys)).isEmpty = false := by
      cases h : (subTypedOT [] (y :: ys)).isEmpty
      · rfl
      · exact False.elim (hb0 (List.isEmpty_iff.mp h))
    have hcond : (HydraRule.bareKeepOne && (subTypedOT [] (y :: ys)).isEmpty) = false := by
      simp [hempty]
    rw [R_stepConst (.inr (by simp [otDom, pDom, hdom, hcap0]))]
    have hstep : stepConstOT [.D (.fin 0) (y :: ys)] =
        [.D (.fin 0) (subTypedOT [.D (.fin u) (subTypedOT [] (y :: ys))] (y :: ys))] := by
      dsimp [stepConstOT, pDom, stepConstP]
      simp [hdom, hcap0, hcond]
    rw [hstep]

/-! ## 5. Complete `OrdRules` Interface Bundle -/

theorem ordRules [BuchholzLicense] : OrdRules where
  ltK_of_ltK_of_leK := ltK_of_ltK_of_leK
  ltK_of_leK_of_ltK := ltK_of_leK_of_ltK
  leK_trans := leK_trans
  ltK_mono_k := ltK_mono_k
  leK_mono_k := leK_mono_k
  ltK_add_left := ltK_add_left
  leK_add_left := leK_add_left
  ltK_append_nonempty := ltK_append_nonempty
  ltK_D_mono := ltK_D_mono
  leK_D_mono := leK_D_mono
  fixed_prefix_pad := fixed_prefix_pad
  d_succ_two_copies := d_succ_two_copies
  d_succ_pad := d_succ_pad
  grade_ladder_pad := grade_ladder_pad
  omega_promote := omega_promote
  leK_dOm_zero := leK_dOm_zero
  towerOmega_double_lt := towerOmega_double_lt
  hasOmega_of_leK := hasOmega_of_leK
  hasOmega_of_ltK := hasOmega_of_ltK
  pDom_even_pass := pDom_even_pass
  pDom_even_capture := pDom_even_capture
  stepConstP_even_nonbare := stepConstP_even_nonbare
  inT0_acc := inT0_acc
  R_zero := R_zero
  R_ge_self := R_ge_self
  R_pos_omega := R_pos_omega
  R_mono_arg := R_mono_arg
  R_mono_leK := R_mono_leK
  R_append := R_append
  R_d0_succ := R_d0_succ
  R_d0_succ2_ge := R_d0_succ2_ge
  R_d0_typed_capture := R_d0_typed_capture

/-! ## 6. Tower Growth Lower Bounds & Composition Absorption -/

theorem hasOmega_towerOmega {d : Nat} (hd : 1 ≤ d) : HasOmega (towerOmega d) := by
  cases d with
  | zero => omega
  | succ _ => rfl

theorem hasOmega_seed {d : Nat} (hd : 1 ≤ d) : HasOmega (seed d) := by
  cases d with
  | zero => omega
  | succ _ => rfl

theorem hasOmega_cTower (r : Nat) : HasOmega (cTower r) :=
  hasOmega_seed (Nat.succ_pos r)

theorem R_cTower_gt [BuchholzLicense] (r x : Nat) : x + 1 ≤ R (cTower r) x :=
  R_pos_omega x (InT0_cTower r) (hasOmega_cTower r)

theorem R_cTower_succ_ge [BuchholzLicense] (r : Nat) {x : Nat} (hx : 1 ≤ x) :
    R (cTower r) (R (cTower r) x) ≤ R (cTower (r + 1)) x := by
  have hlt : LeK 1 (cTower r ++ cTower r) (cTower (r + 1)) :=
    .lt (cTower_double_lt 1 r)
  have hle := R_mono_leK (InT0_append_iff.mpr ⟨InT0_cTower r, InT0_cTower r⟩)
    (InT0_cTower (r + 1)) (Nat.le_refl 1) hx hlt
  rwa [R_append x (InT0_cTower r) (InT0_cTower r)] at hle
where
  InT0_append_iff {a b : OT} : InT0 (a ++ b) ↔ InT0 a ∧ InT0 b := InT_append_iff

theorem R_cTower_mono_idx [BuchholzLicense] {i j x : Nat} (hij : i ≤ j) (hx : 1 ≤ x) :
    R (cTower i) x ≤ R (cTower j) x := by
  induction j with
  | zero =>
    have : i = 0 := Nat.eq_zero_of_le_zero hij
    subst this
    exact Nat.le_refl _
  | succ j ih =>
    by_cases h : i = j + 1
    · subst h
      exact Nat.le_refl _
    · have hij' : i ≤ j := by omega
      have h1 : R (cTower i) x ≤ R (cTower j) x := ih hij'
      have h2 : R (cTower j) x ≤ R (cTower j) (R (cTower j) x) :=
        R_ge_self (R (cTower j) x) (InT0_cTower j)
      have h3 : R (cTower j) (R (cTower j) x) ≤ R (cTower (j + 1)) x :=
        R_cTower_succ_ge j hx
      exact Nat.le_trans h1 (Nat.le_trans h2 h3)

theorem R_cTower_exp_lower [BuchholzLicense] (i : Nat) {x : Nat} (hx : 1 ≤ x) :
    x + 2 ^ i ≤ R (cTower i) x := by
  induction i generalizing x with
  | zero =>
    simpa using R_cTower_gt 0 x
  | succ i ih =>
    have h1 : x + 2 ^ i ≤ R (cTower i) x := ih hx
    have hx' : 1 ≤ R (cTower i) x := Nat.le_trans hx (R_ge_self x (InT0_cTower i))
    have h2 : R (cTower i) x + 2 ^ i ≤ R (cTower i) (R (cTower i) x) := ih hx'
    have h3 : R (cTower i) (R (cTower i) x) ≤ R (cTower (i + 1)) x :=
      R_cTower_succ_ge i hx
    have hpow : 2 ^ (i + 1) = 2 ^ i + 2 ^ i := by
      rw [Nat.pow_succ]
      omega
    omega

/-- Auxiliary capture ladder `H m := [D 0 [D Ω [], D m [D Ω []]]]` for `cTower 1` doubling. -/
private def ladderH (m : Nat) : OT :=
  [.D (.fin 0) [.D .omega [], .D (.fin m) [.D .omega []]]]

private theorem R_ladderH_ge [BuchholzLicense] (m z : Nat) : z + m + 3 ≤ R (ladderH m) z := by
  induction m generalizing z with
  | zero =>
    have hdom : otDom (ladderH 0) = .omega := rfl
    rw [R_stepOmega hdom z]
    change z + 0 + 3 ≤
      R [.D (.fin 0) ([.D .omega []] ++ [.D (.fin 0) [.D (.fin (z - 1)) []]])] (z + 1)
    have hle1 : LeK 1 [.D (.fin 0) ([.D .omega []] ++ oneOT)]
        [.D (.fin 0) ([.D .omega []] ++ [.D (.fin 0) [.D (.fin (z - 1)) []]])] :=
      leK_D_mono (.fin 0) (leK_add_left [.D .omega []] (oneOT_leK_of_ne_nil (by simp)))
    have hrmono : R [.D (.fin 0) ([.D .omega []] ++ oneOT)] (z + 1) ≤
        R [.D (.fin 0) ([.D .omega []] ++ [.D (.fin 0) [.D (.fin (z - 1)) []]])] (z + 1) :=
      R_mono_leK (InT0_d0 _) (InT0_d0 _) (Nat.le_refl 1) (Nat.succ_pos z) hle1
    rw [R_d0_succ [.D .omega []] (z + 1)] at hrmono
    have hs1 : (z + 1) + 1 ≤ R (seed 1) (z + 1) := R_cTower_gt 0 (z + 1)
    have hs2 : R (seed 1) (z + 1) + 1 ≤ R (seed 1) (R (seed 1) (z + 1)) :=
      R_cTower_gt 0 (R (seed 1) (z + 1))
    change R (seed 1) (R (seed 1) (z + 1)) ≤ _ at hrmono
    omega
  | succ k ih =>
    have hdom : otDom (ladderH (k + 1)) = .omega := rfl
    rw [R_stepOmega hdom z]
    change z + (k + 1) + 3 ≤
      R [.D (.fin 0) ([.D .omega []] ++ [.D (.fin (k + 1)) [.D (.fin (z - 1)) []]])] (z + 1)
    have hle : LeK 1 [.D (.fin 0) ([.D .omega []] ++ [.D (.fin (k + 1)) []])]
        [.D (.fin 0) ([.D .omega []] ++ [.D (.fin (k + 1)) [.D (.fin (z - 1)) []]])] :=
      leK_D_mono (.fin 0) (leK_add_left [.D .omega []]
        (leK_D_mono (.fin (k + 1)) (nil_leK 1 _)))
    have hrmono := R_mono_leK (x := z + 1) (InT0_d0 _) (InT0_d0 _) (Nat.le_refl 1) (Nat.succ_pos z) hle
    have hcap : R [.D (.fin 0) [.D .omega [], .D (.fin (k + 1)) []]] (z + 1) =
        R (ladderH k) (z + 1) :=
      R_d0_typed_capture (a := [.D .omega [], .D (.fin (k + 1)) []]) (u := k)
        (z + 1) rfl (by simp [subTypedOT, subTypedP])
    have ihz := ih (z + 1)
    change R [.D (.fin 0) [.D .omega [], .D (.fin (k + 1)) []]] (z + 1) ≤ _ at hrmono
    rw [hcap] at hrmono
    omega

/-- `R (cTower 1) y ≥ 2 * y + 2` for every `y ≥ 1`. -/
theorem R_cTower1_double_ge [BuchholzLicense] {y : Nat} (hy : 1 ≤ y) :
    2 * y + 2 ≤ R (cTower 1) y := by
  let B2 : OT := [.D (.fin 0) [.D .omega [], .D .omega []]]
  have hB2_lt : LeK 1 B2 (cTower 1) := by
    have hfan : LtK 1 [.D .omega [], .D .omega []] [.D .omega oneOT] :=
      d_succ_two_copies 1 .omega []
    have h1 : LeK 1 [.D .omega oneOT] [.D .omega [.D .omega []]] :=
      leK_D_mono .omega (oneOT_leK_of_ne_nil (by simp))
    exact .lt (ltK_D_mono (.fin 0) (ltK_of_ltK_of_leK hfan h1))
  have hB2_le : R B2 y ≤ R (cTower 1) y :=
    R_mono_leK (InT0_d0 _) (InT0_cTower 1) (Nat.le_refl 1) hy hB2_lt
  have hdom : otDom B2 = .omega := rfl
  rw [R_stepOmega hdom y] at hB2_le
  change R [.D (.fin 0) [.D .omega [], .D (.fin (y - 1)) []]] (y + 1) ≤ R (cTower 1) y at hB2_le
  cases y with
  | zero => omega
  | succ y0 =>
    cases y0 with
    | zero =>
      -- `y = 1`: `[.D 0 ([.D .omega []] ++ oneOT)]` at `2`
      change R [.D (.fin 0) ([.D .omega []] ++ oneOT)] 2 ≤ R (cTower 1) (0 + 1) at hB2_le
      rw [R_d0_succ [.D .omega []] 2] at hB2_le
      have h1 : 3 ≤ R (seed 1) 2 := R_cTower_gt 0 2
      have h2 : R (seed 1) 2 + 1 ≤ R (seed 1) (R (seed 1) 2) := R_cTower_gt 0 (R (seed 1) 2)
      change R (seed 1) (R (seed 1) 2) ≤ R (cTower 1) (0 + 1) at hB2_le
      omega
    | succ m =>
      -- `y = m + 2`: `y - 1 = m + 1`, capture gives `ladderH m` at `m + 3`
      change R [.D (.fin 0) [.D .omega [], .D (.fin (m + 1)) []]] (m + 3) ≤
        R (cTower 1) (m + 1 + 1) at hB2_le
      have hcap : R [.D (.fin 0) [.D .omega [], .D (.fin (m + 1)) []]] (m + 3) =
          R (ladderH m) (m + 3) :=
        R_d0_typed_capture (a := [.D .omega [], .D (.fin (m + 1)) []]) (u := m)
          (m + 3) rfl (by simp [subTypedOT, subTypedP])
      rw [hcap] at hB2_le
      have hH := R_ladderH_ge m (m + 3)
      omega

theorem R_cTower2_quad_ge [BuchholzLicense] {y : Nat} (hy : 1 ≤ y) :
    4 * y + 6 ≤ R (cTower 2) y := by
  have h1 : 2 * y + 2 ≤ R (cTower 1) y := R_cTower1_double_ge hy
  have h2 : 2 * R (cTower 1) y + 2 ≤ R (cTower 1) (R (cTower 1) y) :=
    R_cTower1_double_ge (by omega)
  have h3 : R (cTower 1) (R (cTower 1) y) ≤ R (cTower 2) y :=
    R_cTower_succ_ge 1 hy
  omega

theorem two_pow_gt_self (n : Nat) : n < 2 ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.pow_succ]
    omega

/-- One step of `g x := R (cTower r) (max K (2 * x + 4))` on inputs `≤ R (cTower i) 1`
    is strictly absorbed by `R (cTower (i + 3)) 1` whenever `max r (K + 2) + 2 ≤ i`. -/
theorem step_bound_absorbed [BuchholzLicense] {r K i x : Nat}
    (hi : max r (K + 2) + 2 ≤ i) (hx : x ≤ R (cTower i) 1) :
    R (cTower r) (max K (2 * x + 4)) < R (cTower (i + 3)) 1 := by
  have hi2 : 2 ≤ i := by omega
  have hir : r ≤ i + 1 := by omega
  have hiK : K < 2 ^ i := by
    have hpow := two_pow_gt_self i
    omega
  let Y := R (cTower i) 1
  have hY_exp : 1 + 2 ^ i ≤ Y := R_cTower_exp_lower i (Nat.le_refl 1)
  have hY_pos : 1 ≤ Y := by omega
  have hquad : 4 * Y + 6 ≤ R (cTower 2) Y := R_cTower2_quad_ge hY_pos
  have harg_le_c2 : max K (2 * x + 4) ≤ R (cTower 2) Y := by
    have hK : K ≤ 4 * Y + 6 := by omega
    have h2x : 2 * x + 4 ≤ 4 * Y + 6 := by omega
    exact Nat.le_trans (Nat.max_le.mpr ⟨hK, h2x⟩) hquad
  have hc2_le : R (cTower 2) Y ≤ R (cTower (i + 1)) 1 := by
    have hmono : R (cTower 2) Y ≤ R (cTower i) Y := R_cTower_mono_idx hi2 hY_pos
    exact Nat.le_trans hmono (R_cTower_succ_ge i (Nat.le_refl 1))
  have harg_pos : 1 ≤ max K (2 * x + 4) := by
    have : 4 ≤ max K (2 * x + 4) := Nat.le_trans (by omega) (Nat.le_max_right K (2 * x + 4))
    omega
  have hg1 : R (cTower r) (max K (2 * x + 4)) ≤ R (cTower r) (R (cTower (i + 1)) 1) :=
    R_mono_arg (InT0_cTower r) harg_pos (Nat.le_trans harg_le_c2 hc2_le)
  have hZ_pos : 1 ≤ R (cTower (i + 1)) 1 := by
    have := R_cTower_gt (i + 1) 1
    omega
  have hg2 : R (cTower r) (R (cTower (i + 1)) 1) ≤ R (cTower (i + 2)) 1 :=
    Nat.le_trans (R_cTower_mono_idx hir hZ_pos) (R_cTower_succ_ge (i + 1) (Nat.le_refl 1))
  have hg3 : R (cTower (i + 2)) 1 + 1 ≤ R (cTower (i + 3)) 1 := by
    have hsub : R (cTower (i + 2)) 1 + 1 ≤ R (cTower (i + 2)) (R (cTower (i + 2)) 1) :=
      R_cTower_gt (i + 2) (R (cTower (i + 2)) 1)
    have hsup : R (cTower (i + 2)) (R (cTower (i + 2)) 1) ≤ R (cTower (i + 3)) 1 :=
      R_cTower_succ_ge (i + 2) (Nat.le_refl 1)
    exact Nat.le_trans hsub hsup
  exact Nat.lt_of_le_of_lt (Nat.le_trans hg1 hg2) (by omega)

/-- Iterating `stepBound r K x := R (cTower r) (max K (2 * x + 4))` `b + 1` times from `0`. -/
noncomputable def iterStepBound [HydraRule] (r K : Nat) : Nat → Nat
  | 0 => R (cTower r) (max K 4)
  | b + 1 => R (cTower r) (max K (2 * iterStepBound r K b + 4))

theorem iterStepBound_lt_cTower [BuchholzLicense] (r K b : Nat) :
    let s := max r (K + 2) + 2
    iterStepBound r K b < R (cTower (s + 3 * b + 3)) 1 := by
  intro s
  induction b with
  | zero =>
    have h := step_bound_absorbed (r := r) (K := K) (i := s) (x := 0)
      (Nat.le_refl s) (Nat.zero_le _)
    simpa [iterStepBound] using h
  | succ b ih =>
    have hi : max r (K + 2) + 2 ≤ s + 3 * b + 3 := by omega
    have h := step_bound_absorbed (r := r) (K := K) (i := s + 3 * b + 3)
      (x := iterStepBound r K b) hi (Nat.le_of_lt ih)
    have idx_eq : s + 3 * b + 3 + 3 = s + 3 * (b + 1) + 3 := by omega
    simpa [iterStepBound, idx_eq] using h

end BuchholzOrdinals.Ordinal

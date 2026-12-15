import BuchholzOrdinals.Ordinal.Order

/-!
# Parametric Fixed-Prefix Padding, Two-Copy Fans, Grade Ladders, & `Ω`-Tower Reservoirs

Proves the key Hydra padding and tower-doubling lemmas generically for every `[BuchholzLicense]`:
1. `oneOT_leK_of_ne_nil`: `1 ≤_k b` for every `b ≠ []`.
2. `fixed_prefix_pad`: `A ++ 2 ≤_k A ++ b` for `2 ≤ k`, `A ≠ []`, `b ≠ []`, `b ≠ 1`.
3. `d_succ_two_copies` & `d_succ_pad`: `[D_v b, D_v b] ≺_k [D_v (b + 1)]` and
   `[D_v b] + 2 ≺_k [D_v (b + 1)]` when `[D_v b] ≠ 1`.
4. `grade_ladder_pad` & `omega_promote`: `A + D_j 0 + 2 ≺_k A + D_{j+1} 0` (`j ≥ 1`)
   and `A + D_j 0 ≺_k A + D_Ω 0` (`j + 1 ≤ k`).
5. `towerOmega_double_lt` & `cTower_double_lt`: `D_Ω^m(0) + D_Ω^m(0) ≺_k D_Ω^{m+1}(0)`
   (`m ≥ 1`) and `c^r + c^r ≺_k c^{r+1}`.
-/
set_option autoImplicit false

namespace BuchholzOrdinals.Ordinal

open PALogic.Spec
open BuchholzOrdinals

/-! ## 1. Nonemptiness & Non-Unit Invariants of Step Operations -/

theorem cons_cons_ne_oneOT (x y : PTerm) (ys : OT) : (x :: y :: ys : OT) ≠ oneOT := by
  intro h
  cases h

theorem singleton_D_nonempty_ne_oneOT (v : Label) (x : PTerm) (xs : OT) :
    ([.D v (x :: xs)] : OT) ≠ oneOT := by
  intro h
  cases h

mutual
theorem stepConstP_fan2_valid [HydraRule] :
    (p : PTerm) → pDom p = .fan2 → stepConstP p ≠ [] ∧ stepConstP p ≠ oneOT
  | .D v [], hdom => by
    cases v with
    | fin n => cases n <;> simp [pDom] at hdom
    | omega => simp [pDom] at hdom
  | .D v (y :: ys), hdom => by
    dsimp [stepConstP]
    have hne0 : otDom (y :: ys) ≠ .zero := otDom_cons_ne_zero y ys
    cases hdc : otDom (y :: ys) with
    | zero => exact False.elim (hne0 hdc)
    | one =>
      exact ⟨by simp, cons_cons_ne_oneOT _ _ _⟩
    | fan2 =>
      have ihc := stepConstOT_fan2_valid_aux (y :: ys) hdc
      cases hstep : stepConstOT (y :: ys) with
      | nil => exact False.elim (ihc.1 hstep)
      | cons w ws =>
        exact ⟨by simp, singleton_D_nonempty_ne_oneOT v w ws⟩
    | omega =>
      simp [pDom, hdc] at hdom
    | typed u =>
      let z : OT :=
        if HydraRule.bareKeepOne && (subTypedOT [] (y :: ys)).isEmpty then
          [.D (.fin u) (subTypedOT oneOT (y :: ys))]
        else [.D (.fin u) (subTypedOT [] (y :: ys))]
      have hz : z ≠ [] := by
        dsimp [z]
        split <;> simp
      have hsub : subTypedOT z (y :: ys) ≠ [] :=
        subTypedOT_ne_nil hz (by simp)
      change ([PTerm.D v (subTypedOT z (y :: ys))] : OT) ≠ [] ∧
             ([PTerm.D v (subTypedOT z (y :: ys))] : OT) ≠ oneOT
      cases hs : subTypedOT z (y :: ys) with
      | nil => exact False.elim (hsub hs)
      | cons w ws =>
        exact ⟨by simp, singleton_D_nonempty_ne_oneOT v w ws⟩

theorem stepConstOT_fan2_valid_aux [HydraRule] :
    (b : OT) → otDom b = .fan2 → stepConstOT b ≠ [] ∧ stepConstOT b ≠ oneOT
  | [], hdom => by cases hdom
  | [x], hdom => by
    dsimp [otDom] at hdom
    have hsc : stepConstOT [x] = stepConstP x := by
      dsimp [stepConstOT]
      rw [hdom]
    rw [hsc]
    exact stepConstP_fan2_valid x hdom
  | x :: y :: ys, hdom => by
    dsimp [otDom] at hdom
    have ihy := stepConstOT_fan2_valid_aux (y :: ys) hdom
    dsimp [stepConstOT]
    cases hs : stepConstOT (y :: ys) with
    | nil => exact False.elim (ihy.1 hs)
    | cons w ws =>
      exact ⟨by simp, cons_cons_ne_oneOT x w ws⟩
end

theorem stepConstOT_fan2_valid [HydraRule] {b : OT} (hdom : otDom b = .fan2) :
    stepConstOT b ≠ [] ∧ stepConstOT b ≠ oneOT :=
  stepConstOT_fan2_valid_aux b hdom

theorem stepOmegaOT_valid [HydraRule] {m : Nat} {b : OT}
    (hm : 1 ≤ m) (hdom : otDom b = .omega) :
    stepOmegaOT m b ≠ [] ∧ stepOmegaOT m b ≠ oneOT := by
  cases b with
  | nil => cases hdom
  | cons x xs =>
    cases xs with
    | nil =>
      cases x with
      | D v c =>
        cases c with
        | nil =>
          refine ⟨by simp [stepOmegaOT, stepOmegaP], ?_⟩
          intro h
          simp [stepOmegaOT, stepOmegaP, oneOT] at h
          omega
        | cons y ys =>
          have hne : stepOmegaOT m (y :: ys) ≠ [] := stepOmegaOT_ne_nil m (by simp)
          dsimp [stepOmegaOT, stepOmegaP]
          cases hs : stepOmegaOT m (y :: ys) with
          | nil => exact False.elim (hne hs)
          | cons w ws =>
            exact ⟨by simp, singleton_D_nonempty_ne_oneOT v w ws⟩
    | cons y ys =>
      have hne : stepOmegaOT m (y :: ys) ≠ [] := stepOmegaOT_ne_nil m (by simp)
      dsimp [stepOmegaOT]
      cases hs : stepOmegaOT m (y :: ys) with
      | nil => exact False.elim (hne hs)
      | cons w ws =>
        exact ⟨by simp, cons_cons_ne_oneOT x w ws⟩

theorem subTypedOT_valid {z b : OT} (hz0 : z ≠ []) (hz1 : z ≠ oneOT) (hb : b ≠ []) :
    subTypedOT z b ≠ [] ∧ subTypedOT z b ≠ oneOT := by
  refine ⟨subTypedOT_ne_nil hz0 hb, ?_⟩
  cases b with
  | nil => exact False.elim (hb rfl)
  | cons x xs =>
    cases xs with
    | nil =>
      cases x with
      | D v c =>
        cases c with
        | nil => exact hz1
        | cons y ys =>
          have hne : subTypedOT z (y :: ys) ≠ [] := subTypedOT_ne_nil hz0 (by simp)
          dsimp [subTypedOT, subTypedP]
          cases hs : subTypedOT z (y :: ys) with
          | nil => exact False.elim (hne hs)
          | cons w ws => exact singleton_D_nonempty_ne_oneOT v w ws
    | cons y ys =>
      have hne : subTypedOT z (y :: ys) ≠ [] := subTypedOT_ne_nil hz0 (by simp)
      dsimp [subTypedOT]
      cases hs : subTypedOT z (y :: ys) with
      | nil => exact False.elim (hne hs)
      | cons w ws => exact cons_cons_ne_oneOT x w ws

/-! ## 2. Unit Lower Bound (`1 ≤_k b`) & Fixed-Prefix Padding (`A + 2 ≤_k A + b`) -/

private theorem oneOT_leK_aux [BuchholzLicense] (k : Nat) {b : OT} (hw : WOm b) :
    b ≠ [] → LeK k oneOT b := by
  induction hw with
  | zero =>
    intro hb
    exact False.elim (hb rfl)
  | @stepConst b hdom _ ih =>
    intro hb
    by_cases hb1 : b = oneOT
    · subst hb1
      exact .refl _
    · rcases hdom with h1 | h2
      · have hbeq : b = dropLast b ++ oneOT := eq_dropLast_append_oneOT_of_otDom_one h1
        have hsc : stepConstOT b = dropLast b := stepConstOT_of_otDom_one h1
        have hdl : dropLast b ≠ [] := by
          intro h0
          apply hb1
          rw [hbeq, h0, List.nil_append]
        exact .lt (.stepConst (.inl h1) (ih (by rwa [hsc])))
      · have hv := stepConstOT_fan2_valid h2
        exact .lt (.stepConst (.inr h2) (ih hv.1))
  | @stepOmega b hdom _ ih =>
    intro hb
    exact .lt (.stepOmega hdom (ih (k - 1) (stepOmegaOT_ne_nil (k - 1) hb)))
  | @stepTyped b u _ hdom _ ih =>
    intro hb
    refine .lt (.stepTyped hdom fun e _ => ?_)
    exact ih [.D (.fin u) e] (dNat_in_WFin u e)
      (subTypedOT_ne_nil (by simp) hb)

theorem oneOT_leK_of_ne_nil [BuchholzLicense] {k : Nat} {b : OT} (hb : b ≠ []) :
    LeK k oneOT b :=
  oneOT_leK_aux k (ot_in_WOm b) hb

private theorem fixed_prefix_pad_aux [BuchholzLicense] {k : Nat} {A : OT}
    (hk : 2 ≤ k) (hA : A ≠ []) {b : OT} (hw : WOm b) :
    b ≠ [] → b ≠ oneOT → LeK k (A ++ twoOT) (A ++ b) := by
  induction hw with
  | zero =>
    intro hb _
    exact False.elim (hb rfl)
  | @stepConst b hdom _ ih =>
    intro hb0 hb1
    by_cases hb2 : b = twoOT
    · subst hb2
      exact .refl _
    · rcases hdom with h1 | h2
      · -- `otDom b = .one`: `b = b0 ++ oneOT` with `b0 ≠ []` and `b0 ≠ oneOT`
        have hbeq : b = dropLast b ++ oneOT := eq_dropLast_append_oneOT_of_otDom_one h1
        have hsc : stepConstOT b = dropLast b := stepConstOT_of_otDom_one h1
        have hdl0 : dropLast b ≠ [] := by
          intro h0
          apply hb1
          rw [hbeq, h0, List.nil_append]
        have hdl1 : dropLast b ≠ oneOT := by
          intro h1'
          apply hb2
          rw [hbeq, h1']
          rfl
        apply LeK.lt
        apply LtK.stepConst (.inl (by rwa [otDom_append_of_ne_nil A hb0]))
        rw [stepConstOT_append_of_ne_nil A hb0]
        exact ih (by rwa [hsc]) (by rwa [hsc])
      · -- `otDom b = .fan2`
        have hv := stepConstOT_fan2_valid h2
        apply LeK.lt
        apply LtK.stepConst (.inr (by rwa [otDom_append_of_ne_nil A hb0]))
        rw [stepConstOT_append_of_ne_nil A hb0]
        exact ih hv.1 hv.2
  | @stepOmega b hdom _ ih =>
    intro hb0 _
    have hv := stepOmegaOT_valid (m := k - 1) (by omega) hdom
    apply LeK.lt
    apply LtK.stepOmega (by rwa [otDom_append_of_ne_nil A hb0])
    rw [stepOmegaOT_append_of_ne_nil (k - 1) A hb0]
    exact ih (k - 1) hv.1 hv.2
  | @stepTyped b u _ hdom _ ih =>
    intro hb0 _
    apply LeK.lt
    apply LtK.stepTyped (u := u) (by rwa [otDom_append_of_ne_nil A hb0])
    intro e he
    have he0 : e ≠ [] := by
      rcases he with hne | hemp
      · exact hne
      · rw [subTypedOT_append_of_ne_nil [] A hb0, List.append_eq_nil_iff] at hemp
        exact False.elim (hA hemp.1)
    let z : OT := [.D (.fin u) e]
    have hz0 : z ≠ [] := by simp [z]
    have hz1 : z ≠ oneOT := by
      cases e with
      | nil => exact False.elim (he0 rfl)
      | cons w ws => exact singleton_D_nonempty_ne_oneOT (.fin u) w ws
    have hsub := subTypedOT_valid hz0 hz1 hb0
    rw [subTypedOT_append_of_ne_nil z A hb0]
    exact ih z (dNat_in_WFin u e) hsub.1 hsub.2

theorem fixed_prefix_pad [BuchholzLicense] {k : Nat} {A b : OT}
    (hk : 2 ≤ k) (hA : A ≠ []) (hb0 : b ≠ []) (hb1 : b ≠ oneOT) :
    LeK k (A ++ twoOT) (A ++ b) :=
  fixed_prefix_pad_aux hk hA (ot_in_WOm b) hb0 hb1

/-! ## 3. Successor Fans, Grade Ladders, `Ω` Promotion, & `Ω` Towers -/

theorem d_succ_two_copies [HydraRule] (k : Nat) (v : Label) (b : OT) :
    LtK k [.D v b, .D v b] [.D v (b ++ oneOT)] := by
  have hb1ne : b ++ oneOT ≠ [] := by simp [oneOT]
  have hb1dom : otDom (b ++ oneOT) = .one := otDom_append_oneOT b
  have hdl : dropLast (b ++ oneOT) = b := dropLast_concat b (.D (.fin 0) [])
  cases hcons : b ++ oneOT with
  | nil => exact False.elim (hb1ne hcons)
  | cons x xs =>
    rw [hcons] at hb1dom hdl
    apply LtK.stepConst (.inr (by simp [otDom, pDom, hb1dom]))
    have hstep : stepConstOT [.D v (x :: xs)] = [.D v b, .D v b] := by
      simp [stepConstOT, pDom, stepConstP, hb1dom, hdl]
    rw [hstep]
    exact .refl _

theorem d_succ_pad [BuchholzLicense] {k : Nat} (v : Label) {b : OT}
    (hk : 2 ≤ k) (hne : ([.D v b] : OT) ≠ oneOT) :
    LtK k ([.D v b] ++ twoOT) [.D v (b ++ oneOT)] := by
  have hle : LeK k ([.D v b] ++ twoOT) ([.D v b] ++ [.D v b]) :=
    fixed_prefix_pad hk (by simp) (by simp) hne
  exact ltK_of_leK_of_ltK hle (d_succ_two_copies k v b)

theorem grade_ladder_pad [BuchholzLicense] {k j : Nat} {A : OT}
    (hk : 2 ≤ k) (hj : 1 ≤ j) (hA : A ≠ []) :
    LtK k (A ++ dNat j [] ++ twoOT) (A ++ dNat (j + 1) []) := by
  have hne : dNat (j + 1) [] ≠ [] := by simp [dNat]
  apply LtK.stepTyped (u := j) (by rw [otDom_append_of_ne_nil A hne]; rfl)
  intro e he
  have he0 : e ≠ [] := by
    rcases he with hne' | hemp
    · exact hne'
    · rw [subTypedOT_append_of_ne_nil [] A hne, List.append_eq_nil_iff] at hemp
      exact False.elim (hA hemp.1)
  rw [subTypedOT_append_of_ne_nil [.D (.fin j) e] A hne]
  change LeK k (A ++ dNat j [] ++ twoOT) (A ++ [.D (.fin j) e])
  have hdne : ([.D (.fin j) []] : OT) ≠ oneOT := by
    intro h
    simp [oneOT] at h
    omega
  have hpad : LtK k (dNat j [] ++ twoOT) [.D (.fin j) oneOT] :=
    d_succ_pad (.fin j) (b := []) hk hdne
  have hpadA : LtK k (A ++ (dNat j [] ++ twoOT)) (A ++ [.D (.fin j) oneOT]) :=
    ltK_add_left A hpad
  have he1 : LeK k (A ++ [.D (.fin j) oneOT]) (A ++ [.D (.fin j) e]) :=
    leK_add_left A (leK_D_mono (.fin j) (oneOT_leK_of_ne_nil he0))
  rw [List.append_assoc]
  exact .lt (ltK_of_ltK_of_leK hpadA he1)

theorem omega_promote [BuchholzLicense] {k j : Nat} (A : OT) (hjk : j + 1 ≤ k) :
    LtK k (A ++ dNat j []) (A ++ dOm []) := by
  have hd : LtK k (dNat j []) (dOm []) :=
    .stepOmega rfl (dNat_leK_mono (by omega))
  exact ltK_add_left A hd

theorem towerOmega_ne_nil {m : Nat} (hm : 1 ≤ m) : towerOmega m ≠ [] := by
  cases m with
  | zero => omega
  | succ _ => simp [towerOmega]

theorem towerOmega_ne_oneOT {m : Nat} (hm : 1 ≤ m) : towerOmega m ≠ oneOT := by
  cases m with
  | zero => omega
  | succ _ =>
    intro h
    simp [towerOmega, oneOT] at h

theorem towerOmega_double_lt [BuchholzLicense] {k m : Nat} (hm : 1 ≤ m) :
    LtK k (towerOmega m ++ towerOmega m) (towerOmega (m + 1)) := by
  induction m with
  | zero => omega
  | succ n ih =>
    cases n with
    | zero =>
      -- Base `m = 1`: `[D Ω [], D Ω []] ≺_k [D Ω 1] ≤_k [D Ω [D Ω []]]`
      have hfan : LtK k (towerOmega 1 ++ towerOmega 1) [.D .omega oneOT] :=
        d_succ_two_copies k .omega []
      have hbody : LeK k [.D .omega oneOT] (towerOmega 2) :=
        leK_D_mono .omega (oneOT_leK_of_ne_nil (by simp [towerOmega]))
      exact ltK_of_ltK_of_leK hfan hbody
    | succ r =>
      have hm' : 1 ≤ r + 1 := by omega
      have ih' : LtK k (towerOmega (r + 1) ++ towerOmega (r + 1)) (towerOmega (r + 2)) :=
        ih hm'
      have hone : LeK k (towerOmega (r + 1) ++ oneOT)
          (towerOmega (r + 1) ++ towerOmega (r + 1)) :=
        leK_add_left (towerOmega (r + 1)) (oneOT_leK_of_ne_nil (towerOmega_ne_nil hm'))
      have hsucc : LtK k (towerOmega (r + 1) ++ oneOT) (towerOmega (r + 2)) :=
        ltK_of_leK_of_ltK hone ih'
      have hfan : LtK k (towerOmega (r + 2) ++ towerOmega (r + 2))
          [.D .omega (towerOmega (r + 1) ++ oneOT)] :=
        d_succ_two_copies k .omega (towerOmega (r + 1))
      exact ltK_of_ltK_of_leK hfan (.lt (ltK_D_mono .omega hsucc))

theorem cTower_double_lt [BuchholzLicense] (k r : Nat) :
    LtK k (cTower r ++ cTower r) (cTower (r + 1)) := by
  have hm : 1 ≤ r + 1 := by omega
  have hone : LeK k (towerOmega (r + 1) ++ oneOT)
      (towerOmega (r + 1) ++ towerOmega (r + 1)) :=
    leK_add_left (towerOmega (r + 1)) (oneOT_leK_of_ne_nil (towerOmega_ne_nil hm))
  have hsucc : LtK k (towerOmega (r + 1) ++ oneOT) (towerOmega (r + 2)) :=
    ltK_of_leK_of_ltK hone (towerOmega_double_lt hm)
  have hfan : LtK k (cTower r ++ cTower r) [.D (.fin 0) (towerOmega (r + 1) ++ oneOT)] :=
    d_succ_two_copies k (.fin 0) (towerOmega (r + 1))
  exact ltK_of_ltK_of_leK hfan (.lt (ltK_D_mono (.fin 0) hsucc))

end BuchholzOrdinals.Ordinal

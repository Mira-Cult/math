import BuchholzOrdinals.Ordinal.Defs

/-!
# Parametric External Accessibility (`W_n`, `W_Ω`) & Structural Foundations on `OT`

Implements Buchholz (1987) §2 external accessibility generically for every `[BuchholzLicense]`:
1. Exact structural lemmas for `otDom`, `dropLast`, `subTypedOT`, `stepOmegaOT`,
   `stepConstOT`, and `InT` / `InT0` over `[HydraRule]` / `[BuchholzLicense]`.
2. Cumulative accessibility predicates `WFin n` (`n : Nat`) and `WOm` via the strictly
   positive generic closure `WGen [HydraRule]`.
3. Monotonicity, ordered-sum (`++`) closure, `WOm`-closure of
   `WClosedBody b := (∀ n, WFin n [D n b]) ∧ WOm [D Ω b]`, universal membership
   `∀ a, WOm a`, `InT (.fin n) a → WFin n a`, and `inT0_acc : InT0 a → Acc T0Rel a`.
-/
set_option autoImplicit false

namespace BuchholzOrdinals.Ordinal

open PALogic.Spec
open BuchholzOrdinals

/-! ## 1. Structural Lemmas for Domains and Rightmost Operations -/

mutual
theorem pDom_ne_zero [HydraRule] : (p : PTerm) → pDom p ≠ .zero
  | .D v [] => by
    cases v with
    | fin n => cases n <;> simp [pDom]
    | omega => simp [pDom]
  | .D v (x :: xs) => by
    have hne : otDom (x :: xs) ≠ .zero := by
      rcases otDom_nil_or_ne_zero (x :: xs) with h | h
      · cases h
      · exact h
    simp only [pDom]
    cases hd : otDom (x :: xs) with
    | zero => exact False.elim (hne hd)
    | one => simp
    | fan2 => simp
    | omega => simp
    | typed u =>
      cases v with
      | fin v0 => cases hcap : HydraRule.captureFin v0 u <;> simp [hcap]
      | omega => simp

theorem otDom_nil_or_ne_zero [HydraRule] : (a : List PTerm) → a = [] ∨ otDom a ≠ .zero
  | [] => .inl rfl
  | [x] => .inr (pDom_ne_zero x)
  | _ :: y :: ys =>
    match otDom_nil_or_ne_zero (y :: ys) with
    | .inl h => by cases h
    | .inr h => .inr h
end

theorem otDom_cons_ne_zero [HydraRule] (x : PTerm) (xs : List PTerm) :
    otDom (x :: xs) ≠ .zero := by
  rcases otDom_nil_or_ne_zero (x :: xs) with h | h
  · cases h
  · exact h

theorem otDom_eq_zero_iff [HydraRule] (a : OT) : otDom a = .zero ↔ a = [] := by
  cases a with
  | nil => simp [otDom]
  | cons x xs =>
    constructor
    · intro h
      exact False.elim (otDom_cons_ne_zero x xs h)
    · intro h
      cases h

theorem ne_nil_of_otDom_ne_zero [HydraRule] {a : OT} (h : otDom a ≠ .zero) : a ≠ [] := by
  intro ha
  subst ha
  exact h rfl

theorem pDom_eq_one_iff [HydraRule] (p : PTerm) : pDom p = .one ↔ p = .D (.fin 0) [] := by
  cases p with
  | D v b =>
    cases b with
    | nil =>
      cases v with
      | fin n =>
        cases n with
        | zero => simp [pDom]
        | succ u => simp [pDom]
      | omega => simp [pDom]
    | cons x xs =>
      have hne : otDom (x :: xs) ≠ .zero := otDom_cons_ne_zero x xs
      simp only [pDom]
      constructor
      · intro h
        cases hd : otDom (x :: xs) with
        | zero => exact False.elim (hne hd)
        | one => rw [hd] at h; cases h
        | fan2 => rw [hd] at h; cases h
        | omega => rw [hd] at h; cases h
        | typed u =>
          rw [hd] at h
          cases v with
          | fin v0 =>
            cases hv : HydraRule.captureFin v0 u <;> simp [hv] at h
          | omega => cases h
      · intro h
        cases h

theorem otDom_append_of_ne_nil [HydraRule] (a : OT) {b : OT} (hb : b ≠ []) :
    otDom (a ++ b) = otDom b := by
  induction a with
  | nil => rfl
  | cons x xs ih =>
    cases xs with
    | nil =>
      cases b with
      | nil => exact False.elim (hb rfl)
      | cons y ys => rfl
    | cons x' xs' =>
      simpa [List.cons_append, otDom] using ih

theorem subTypedOT_append_of_ne_nil (z a : OT) {b : OT} (hb : b ≠ []) :
    subTypedOT z (a ++ b) = a ++ subTypedOT z b := by
  induction a with
  | nil => rfl
  | cons x xs ih =>
    cases xs with
    | nil =>
      cases b with
      | nil => exact False.elim (hb rfl)
      | cons y ys => rfl
    | cons x' xs' =>
      simp [List.cons_append, subTypedOT]
      exact ih

theorem stepOmegaOT_append_of_ne_nil (k : Nat) (a : OT) {b : OT} (hb : b ≠ []) :
    stepOmegaOT k (a ++ b) = a ++ stepOmegaOT k b := by
  induction a with
  | nil => rfl
  | cons x xs ih =>
    cases xs with
    | nil =>
      cases b with
      | nil => exact False.elim (hb rfl)
      | cons y ys => rfl
    | cons x' xs' =>
      simp [List.cons_append, stepOmegaOT]
      exact ih

theorem stepConstOT_append_of_ne_nil [HydraRule] (a : OT) {b : OT} (hb : b ≠ []) :
    stepConstOT (a ++ b) = a ++ stepConstOT b := by
  induction a with
  | nil => rfl
  | cons x xs ih =>
    cases xs with
    | nil =>
      cases b with
      | nil => exact False.elim (hb rfl)
      | cons y ys => rfl
    | cons x' xs' =>
      simp [List.cons_append, stepConstOT]
      exact ih

theorem dropLast_append_of_ne_nil {α : Type} (a : List α) {b : List α} (hb : b ≠ []) :
    dropLast (a ++ b) = a ++ dropLast b := by
  induction a with
  | nil => rfl
  | cons x xs ih =>
    cases xs with
    | nil =>
      cases b with
      | nil => exact False.elim (hb rfl)
      | cons y ys => rfl
    | cons x' xs' =>
      simp [List.cons_append, dropLast]
      exact ih

theorem dropLast_concat {α : Type} (a : List α) (x : α) :
    dropLast (a ++ [x]) = a := by
  rw [dropLast_append_of_ne_nil a (by simp)]
  simp [dropLast]

theorem otDom_concat [HydraRule] (a : OT) (x : PTerm) :
    otDom (a ++ [x]) = pDom x := by
  rw [otDom_append_of_ne_nil a (by simp)]
  rfl

theorem otDom_append_oneOT [HydraRule] (a : OT) : otDom (a ++ oneOT) = .one :=
  otDom_concat a (.D (.fin 0) [])

theorem stepConstOT_oneOT [HydraRule] : stepConstOT oneOT = [] := rfl

theorem stepConstOT_append_oneOT [HydraRule] (a : OT) : stepConstOT (a ++ oneOT) = a := by
  rw [stepConstOT_append_of_ne_nil a (by decide), stepConstOT_oneOT, List.append_nil]

theorem stepConstOT_of_otDom_one [HydraRule] {b : OT} (h : otDom b = .one) :
    stepConstOT b = dropLast b := by
  induction b with
  | nil => cases h
  | cons x xs ih =>
    cases xs with
    | nil =>
      simp [otDom] at h
      simp [stepConstOT, h, dropLast]
    | cons y ys =>
      simp only [otDom] at h
      simp [stepConstOT, dropLast, ih h]

theorem eq_dropLast_append_oneOT_of_otDom_one [HydraRule] {b : OT} (h : otDom b = .one) :
    b = dropLast b ++ oneOT := by
  induction b with
  | nil => cases h
  | cons x xs ih =>
    cases xs with
    | nil =>
      simp only [otDom, pDom_eq_one_iff] at h
      subst h
      rfl
    | cons y ys =>
      simp only [otDom] at h
      simp [dropLast, List.cons_append]
      exact ih h

mutual
theorem subTypedP_ne_nil {z : OT} (hz : z ≠ []) : (p : PTerm) → subTypedP z p ≠ []
  | .D _ [] => hz
  | .D _ (_ :: _) => by simp [subTypedP]

theorem subTypedOT_ne_nil {z : OT} (hz : z ≠ []) :
    {b : OT} → b ≠ [] → subTypedOT z b ≠ []
  | [], hb => False.elim (hb rfl)
  | [x], _ => subTypedP_ne_nil hz x
  | _ :: _ :: _, _ => by simp [subTypedOT]
end

mutual
theorem stepOmegaP_ne_nil (m : Nat) : (p : PTerm) → stepOmegaP m p ≠ []
  | .D _ [] => by simp [stepOmegaP]
  | .D _ (_ :: _) => by simp [stepOmegaP]

theorem stepOmegaOT_ne_nil (m : Nat) : {b : OT} → b ≠ [] → stepOmegaOT m b ≠ []
  | [], hb => False.elim (hb rfl)
  | [x], _ => stepOmegaP_ne_nil m x
  | _ :: _ :: _, _ => by simp [stepOmegaOT]
end

/-! ## 2. `InT` / `InT0` Preservation Lemmas -/

theorem InT_nil (v : Label) : InT v [] := by
  intro p hp
  cases hp

theorem InT_cons_iff {v : Label} {x : PTerm} {xs : OT} :
    InT v (x :: xs) ↔ (match x with | .D w _ => Label.le w v) ∧ InT v xs := by
  constructor
  · intro h
    exact ⟨h x (.head _), fun p hp => h p (.tail _ hp)⟩
  · rintro ⟨hx, hxs⟩ p hp
    cases hp with
    | head => exact hx
    | tail _ hp' => exact hxs p hp'

theorem InT_append_iff {v : Label} {a b : OT} :
    InT v (a ++ b) ↔ InT v a ∧ InT v b := by
  induction a with
  | nil =>
    simp [InT_nil]
  | cons x xs ih =>
    simp [List.cons_append, InT_cons_iff, ih, and_assoc]

theorem Label.le_trans {a b c : Label} (hab : Label.le a b) (hbc : Label.le b c) :
    Label.le a c := by
  cases a <;> cases b <;> cases c <;> simp [Label.le] at hab hbc ⊢
  omega

theorem InT_mono {u v : Label} (huv : Label.le u v) {a : OT} (ha : InT u a) : InT v a := by
  intro p hp
  have h := ha p hp
  cases p with
  | D w _ => exact Label.le_trans h huv

theorem InT0_d0 (b : OT) : InT0 [.D (.fin 0) b] := by
  simp [InT0, InT, Label.le]

theorem InT0_oneOT : InT0 oneOT := InT0_d0 []

theorem InT0_twoOT : InT0 twoOT := by
  intro p hp
  simp [twoOT] at hp
  rcases hp with rfl | rfl <;> simp [Label.le]

theorem InT0_seed (d : Nat) : InT0 (seed d) := InT0_d0 (towerOmega d)

theorem InT0_cTower (r : Nat) : InT0 (cTower r) := InT0_seed (r + 1)

theorem eq_fin_zero_of_le_fin_zero {w : Label} (hw : Label.le w (.fin 0)) : w = .fin 0 := by
  cases w with
  | fin n => exact congrArg Label.fin (Nat.eq_zero_of_le_zero hw)
  | omega => exact False.elim hw

theorem InT0_not_typed [BuchholzLicense] {a : OT} (ha : InT0 a) (u : Nat) :
    otDom a ≠ .typed u := by
  induction a with
  | nil => simp [otDom]
  | cons x xs ih =>
    rw [InT0, InT_cons_iff] at ha
    cases xs with
    | nil =>
      cases x with
      | D w b =>
        have hw0 := eq_fin_zero_of_le_fin_zero ha.1
        subst hw0
        cases b with
        | nil => simp [otDom, pDom]
        | cons y ys =>
          simp only [otDom, pDom]
          cases hd : otDom (y :: ys) with
          | zero => simp
          | one => simp
          | fan2 => simp
          | omega => simp
          | typed u' => simp [captureFin_zero u']
    | cons y ys =>
      exact ih ha.2

theorem InT0_stepConst [HydraRule] {a : OT} (ha : InT0 a) : InT0 (stepConstOT a) := by
  induction a with
  | nil => exact InT_nil _
  | cons x xs ih =>
    rw [InT0, InT_cons_iff] at ha
    cases xs with
    | nil =>
      cases x with
      | D w b =>
        have hw0 := eq_fin_zero_of_le_fin_zero ha.1
        subst hw0
        cases b with
        | nil =>
          simp [stepConstOT, pDom, InT0, InT_nil]
        | cons y ys =>
          have hne : otDom (y :: ys) ≠ .zero := otDom_cons_ne_zero y ys
          have hpne : pDom (.D (.fin 0) (y :: ys)) ≠ .one := by
            intro hp1
            rw [pDom_eq_one_iff] at hp1
            cases hp1
          have hsc : stepConstOT [.D (.fin 0) (y :: ys)] = stepConstP (.D (.fin 0) (y :: ys)) := by
            dsimp [stepConstOT]
            cases hpd : pDom (.D (.fin 0) (y :: ys))
            · rfl
            · exact False.elim (hpne hpd)
            · rfl
            · rfl
            · rfl
          rw [hsc]
          simp only [stepConstP]
          cases hd : otDom (y :: ys) with
          | zero => exact False.elim (hne hd)
          | one =>
            intro p hp
            simp at hp
            rcases hp with rfl | rfl <;> simp [Label.le]
          | fan2 => exact InT0_d0 _
          | omega => exact InT0_d0 _
          | typed u => exact InT0_d0 _
    | cons y ys =>
      simp only [stepConstOT, InT0, InT_cons_iff]
      exact ⟨ha.1, ih ha.2⟩

theorem InT0_stepOmega [HydraRule] {a : OT} (ha : InT0 a) (hdom : otDom a = .omega) (m : Nat) :
    InT0 (stepOmegaOT m a) := by
  induction a with
  | nil => cases hdom
  | cons x xs ih =>
    rw [InT0, InT_cons_iff] at ha
    cases xs with
    | nil =>
      cases x with
      | D w b =>
        have hw0 := eq_fin_zero_of_le_fin_zero ha.1
        subst hw0
        cases b with
        | nil => simp [otDom, pDom] at hdom
        | cons y ys =>
          simp [stepOmegaOT, stepOmegaP]
          exact InT0_d0 _
    | cons y ys =>
      simp only [otDom] at hdom
      simp only [stepOmegaOT, InT0, InT_cons_iff]
      exact ⟨ha.1, ih ha.2 hdom⟩

/-! ## 3. Cumulative External Accessibility (`WGen`, `WFin`, `WOm`) -/

/-- Generic inductive closure over `.one`/`.fan2`, `.omega`, and allowed `.typed u` domains/inputs. -/
inductive WGen [HydraRule] (allowDom : Nat → Prop) (allowInput : Nat → OT → Prop) : OT → Prop where
  | zero : WGen allowDom allowInput []
  | stepConst {a : OT} :
      (otDom a = .one ∨ otDom a = .fan2) →
      WGen allowDom allowInput (stepConstOT a) →
      WGen allowDom allowInput a
  | stepOmega {a : OT} :
      otDom a = .omega →
      (∀ m : Nat, WGen allowDom allowInput (stepOmegaOT m a)) →
      WGen allowDom allowInput a
  | stepTyped {a : OT} {u : Nat} :
      allowDom u →
      otDom a = .typed u →
      (∀ z : OT, allowInput u z → WGen allowDom allowInput (subTypedOT z a)) →
      WGen allowDom allowInput a

theorem WGen.congr_mono [HydraRule] {D1 D2 : Nat → Prop} {I1 I2 : Nat → OT → Prop}
    (hD : ∀ u, D1 u → D2 u)
    (hI : ∀ u, D1 u → ∀ z, I2 u z → I1 u z)
    {a : OT} (ha : WGen D1 I1 a) : WGen D2 I2 a := by
  induction ha with
  | zero => exact .zero
  | stepConst hdom _ ih => exact .stepConst hdom ih
  | stepOmega hdom _ ih => exact .stepOmega hdom ih
  | stepTyped hu hdom _ ih =>
    exact .stepTyped (hD _ hu) hdom (fun z hz => ih z (hI _ hu z hz))

theorem WGen.append [HydraRule] {D : Nat → Prop} {I : Nat → OT → Prop} {a b : OT}
    (ha : WGen D I a) (hb : WGen D I b) : WGen D I (a ++ b) := by
  induction hb with
  | zero => simpa using ha
  | @stepConst b hdom _ ih =>
    have hbne : b ≠ [] := by
      rcases hdom with h | h
      · exact ne_nil_of_otDom_ne_zero (by rw [h]; decide)
      · exact ne_nil_of_otDom_ne_zero (by rw [h]; decide)
    apply WGen.stepConst
    · rwa [otDom_append_of_ne_nil a hbne]
    · rwa [stepConstOT_append_of_ne_nil a hbne]
  | @stepOmega b hdom _ ih =>
    have hbne : b ≠ [] := ne_nil_of_otDom_ne_zero (by rw [hdom]; decide)
    apply WGen.stepOmega
    · rwa [otDom_append_of_ne_nil a hbne]
    · intro m
      rw [stepOmegaOT_append_of_ne_nil m a hbne]
      exact ih m
  | @stepTyped b u hu hdom _ ih =>
    have hbne : b ≠ [] := ne_nil_of_otDom_ne_zero (by rw [hdom]; intro h; cases h)
    apply WGen.stepTyped hu
    · rwa [otDom_append_of_ne_nil a hbne]
    · intro z hz
      rw [subTypedOT_append_of_ne_nil z a hbne]
      exact ih z hz

theorem WGen.oneOT [HydraRule] {D : Nat → Prop} {I : Nat → OT → Prop} : WGen D I oneOT :=
  .stepConst (.inl rfl) .zero

/-- Primitive-recursive family of lower accessibility predicates `W_u` (`u < n`). -/
def WFinRec [HydraRule] : Nat → Nat → OT → Prop
  | 0, _, _ => False
  | n + 1, u, z =>
      if u = n then WGen (fun w => w < n) (WFinRec n) z
      else WFinRec n u z

/-- Finite-level external accessibility `W_n` (`n : Nat`). -/
abbrev WFin [HydraRule] (n : Nat) : OT → Prop :=
  WGen (fun w => w < n) (WFinRec n)

/-- Full `Ω`-level external accessibility `W_Ω`. -/
abbrev WOm [HydraRule] : OT → Prop :=
  WGen (fun _ => True) WFin

theorem WFinRec_iff [HydraRule] {n u : Nat} (hun : u < n) (z : OT) :
    WFinRec n u z ↔ WFin u z := by
  induction n with
  | zero => omega
  | succ n ih =>
    simp only [WFinRec]
    by_cases h : u = n
    · subst h
      simp [WFin]
    · simp [h]
      exact ih (by omega)

theorem WFin_mono [HydraRule] {u v : Nat} (huv : u ≤ v) {a : OT} (ha : WFin u a) : WFin v a := by
  refine WGen.congr_mono (fun w hw => Nat.lt_of_lt_of_le hw huv) ?_ ha
  intro w hwu z hz
  have hwv : w < v := Nat.lt_of_lt_of_le hwu huv
  exact (WFinRec_iff hwu z).mpr ((WFinRec_iff hwv z).mp hz)

theorem WFin_to_WOm [HydraRule] {n : Nat} {a : OT} (ha : WFin n a) : WOm a := by
  refine WGen.congr_mono (fun _ _ => trivial) ?_ ha
  intro w hwn z hz
  exact (WFinRec_iff hwn z).mpr hz

theorem WFin_append [HydraRule] {n : Nat} {a b : OT} (ha : WFin n a) (hb : WFin n b) :
    WFin n (a ++ b) :=
  WGen.append ha hb

theorem WOm_append [HydraRule] {a b : OT} (ha : WOm a) (hb : WOm b) : WOm (a ++ b) :=
  WGen.append ha hb

theorem oneOT_in_WFin [HydraRule] (n : Nat) : WFin n oneOT := WGen.oneOT

theorem oneOT_in_WOm [HydraRule] : WOm oneOT := WGen.oneOT

/-- Buchholz's `X` predicate: `D_v(b) ∈ W_v` for every `v ≤ Ω`. -/
def WClosedBody [HydraRule] (b : OT) : Prop :=
  (∀ n : Nat, WFin n [.D (.fin n) b]) ∧ WOm [.D .omega b]

theorem WClosedBody_nil [HydraRule] : WClosedBody [] := by
  have hfin : ∀ n : Nat, WFin n [.D (.fin n) []] := by
    intro n
    cases n with
    | zero => exact oneOT_in_WFin 0
    | succ u =>
      apply WGen.stepTyped (u := u) (Nat.lt_succ_self u) rfl
      intro z hz
      have hzu : WFin u z := (WFinRec_iff (Nat.lt_succ_self u) z).mp hz
      simpa [subTypedOT, subTypedP] using WFin_mono (Nat.le_succ u) hzu
  refine ⟨hfin, ?_⟩
  apply WGen.stepOmega rfl
  intro m
  simpa [stepOmegaOT, stepOmegaP] using WFin_to_WOm (hfin m)

theorem WOm_imp_WClosedBody [BuchholzLicense] {b : OT} (hb : WOm b) : WClosedBody b := by
  induction hb with
  | zero => exact WClosedBody_nil
  | @stepConst b hdom _ ih =>
    cases b with
    | nil =>
      rcases hdom with h | h <;> cases h
    | cons x xs =>
      rcases hdom with h1 | h2
      · -- `otDom (x :: xs) = .one`: `stepConstOT (x :: xs) = dropLast (x :: xs)`
        have hsc : stepConstOT (x :: xs) = dropLast (x :: xs) := stepConstOT_of_otDom_one h1
        rw [hsc] at ih
        refine ⟨fun n => ?_, ?_⟩
        · apply WGen.stepConst (.inr (by simp [otDom, pDom, h1]))
          have hstep : stepConstOT [.D (.fin n) (x :: xs)] =
              [.D (.fin n) (dropLast (x :: xs))] ++ [.D (.fin n) (dropLast (x :: xs))] := by
            simp [stepConstOT, pDom, stepConstP, h1]
          rw [hstep]
          exact WFin_append (ih.1 n) (ih.1 n)
        · apply WGen.stepConst (.inr (by simp [otDom, pDom, h1]))
          have hstep : stepConstOT [.D .omega (x :: xs)] =
              [.D .omega (dropLast (x :: xs))] ++ [.D .omega (dropLast (x :: xs))] := by
            simp [stepConstOT, pDom, stepConstP, h1]
          rw [hstep]
          exact WOm_append ih.2 ih.2
      · -- `otDom (x :: xs) = .fan2`
        refine ⟨fun n => ?_, ?_⟩
        · apply WGen.stepConst (.inr (by simp [otDom, pDom, h2]))
          simpa [stepConstOT, pDom, stepConstP, h2] using ih.1 n
        · apply WGen.stepConst (.inr (by simp [otDom, pDom, h2]))
          simpa [stepConstOT, pDom, stepConstP, h2] using ih.2
  | @stepOmega b hdom _ ih =>
    cases b with
    | nil => cases hdom
    | cons x xs =>
      refine ⟨fun n => ?_, ?_⟩
      · apply WGen.stepOmega (by simp [otDom, pDom, hdom])
        intro m
        simpa [stepOmegaOT, stepOmegaP] using (ih m).1 n
      · apply WGen.stepOmega (by simp [otDom, pDom, hdom])
        intro m
        simpa [stepOmegaOT, stepOmegaP] using (ih m).2
  | @stepTyped b u _ hdom _ ih =>
    cases b with
    | nil => cases hdom
    | cons x xs =>
      refine ⟨fun n => ?_, ?_⟩
      · cases hcap : HydraRule.captureFin n u with
        | true =>
          -- Capture case (`captureFin n u = true`)
          apply WGen.stepConst (.inr (by simp [otDom, pDom, hdom, hcap]))
          let b0 := subTypedOT [] (x :: xs)
          let z : OT :=
            if HydraRule.bareKeepOne && b0.isEmpty then
              [.D (.fin u) (subTypedOT oneOT (x :: xs))]
            else [.D (.fin u) b0]
          have hz : WFin u z := by
            dsimp [z]
            split
            · exact (ih oneOT (oneOT_in_WFin u)).1 u
            · exact (ih [] .zero).1 u
          have hstep : stepConstOT [.D (.fin n) (x :: xs)] =
              [.D (.fin n) (subTypedOT z (x :: xs))] := by
            simp [stepConstOT, pDom, stepConstP, hdom, hcap, b0, z]
          rw [hstep]
          exact (ih z hz).1 n
        | false =>
          -- Pass-through case (`captureFin n u = false`, hence `u < n` by `capture_of_le`)
          have hun : u < n := lt_of_captureFin_false hcap
          apply WGen.stepTyped (u := u) hun (by simp [otDom, pDom, hdom, hcap])
          intro z hz
          have hzu : WFin u z := (WFinRec_iff hun z).mp hz
          simpa [subTypedOT, subTypedP] using (ih z hzu).1 n
      · -- `D_Ω` pass-through case
        apply WGen.stepTyped (u := u) trivial (by simp [otDom, pDom, hdom])
        intro z hz
        simpa [subTypedOT, subTypedP] using (ih z hz).2

mutual
theorem pterm_in_WOm [BuchholzLicense] : (p : PTerm) → WOm [p]
  | .D v b => by
    have hb : WClosedBody b := WOm_imp_WClosedBody (ot_in_WOm b)
    cases v with
    | fin n => exact WFin_to_WOm (hb.1 n)
    | omega => exact hb.2

theorem ot_in_WOm [BuchholzLicense] : (a : OT) → WOm a
  | [] => .zero
  | p :: ps => by
    simpa using WOm_append (pterm_in_WOm p) (ot_in_WOm ps)
end

theorem dNat_in_WFin [BuchholzLicense] (n : Nat) (b : OT) : WFin n [.D (.fin n) b] :=
  (WOm_imp_WClosedBody (ot_in_WOm b)).1 n

theorem dOm_in_WOm [BuchholzLicense] (b : OT) : WOm [.D .omega b] :=
  (WOm_imp_WClosedBody (ot_in_WOm b)).2

theorem inT_fin_WFin [BuchholzLicense] {n : Nat} {a : OT} (ha : InT (.fin n) a) : WFin n a := by
  induction a with
  | nil => exact .zero
  | cons p ps ih =>
    rw [InT_cons_iff] at ha
    cases p with
    | D w b =>
      cases w with
      | fin m =>
        simp [Label.le] at ha
        have hp : WFin n [.D (.fin m) b] := WFin_mono ha.1 (dNat_in_WFin m b)
        simpa using WFin_append hp (ih ha.2)
      | omega =>
        simp [Label.le] at ha

/-! ## 4. Operational `T0Rel` Well-Foundedness -/

theorem WGen.acc_T0Rel [HydraRule] {D : Nat → Prop} {I : Nat → OT → Prop} {a : OT}
    (ha : WGen D I a) : Acc T0Rel a := by
  induction ha with
  | zero =>
    refine Acc.intro [] fun y hy => ?_
    rcases hy with ⟨hdom, _⟩ | ⟨hdom, _⟩
    · rcases hdom with h | h <;> cases h
    · cases hdom
  | stepConst hdom _ ih =>
    refine Acc.intro _ fun y hy => ?_
    rcases hy with ⟨_, rfl⟩ | ⟨hom, _⟩
    · exact ih
    · rcases hdom with h | h <;> rw [h] at hom <;> cases hom
  | stepOmega hdom _ ih =>
    refine Acc.intro _ fun y hy => ?_
    rcases hy with ⟨hc, _⟩ | ⟨_, m, rfl⟩
    · rcases hc with h | h <;> rw [hdom] at h <;> cases h
    · exact ih m
  | stepTyped _ hdom _ _ =>
    refine Acc.intro _ fun y hy => ?_
    rcases hy with ⟨hc, _⟩ | ⟨hom, _⟩
    · rcases hc with h | h <;> rw [hdom] at h <;> cases h
    · rw [hdom] at hom; cases hom

/-- Every `a : OT` is accessible under `T0Rel` for any `[BuchholzLicense]`. -/
theorem acc_T0Rel [BuchholzLicense] (a : OT) : Acc T0Rel a :=
  WGen.acc_T0Rel (ot_in_WOm a)

/-- External accessibility of `T_0` under `T0Rel` (`OrdRules.inT0_acc`). -/
theorem inT0_acc [BuchholzLicense] {a : OT} (_ : InT0 a) : Acc T0Rel a :=
  acc_T0Rel a

end BuchholzOrdinals.Ordinal

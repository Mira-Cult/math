import BuchholzOrdinals.ProofTheory.InfForm

/-!
# Stratified `Ω_{i+1}` Infinitary Calculus (`CFProof`, `InfProof`), Ordinal Ladders, & Structural Rules

Defines:
1. Syntactic `OT` domain/substitution/bearing lemmas and derived `OrdRules` ordinal comparison
   helpers (`towerOmega` arithmetic, wrapper `+1`/`+2` lifts, and `towerLadder` for `N`-guarded
   iteration).
2. Sequent negative-guard budget `seqK K Γ = max K { 2j + 2 : ¬N(j) ∈ Γ }`.
3. Strictly-positive stage-stratified cut-free derivations `CFProof m a K Γ` (`Ω_{i+1}` rules of
   stage `i < m` only, with small `N`-cuts `cutN`) and full derivations `InfProof r a K Γ` (adding
   cuts of rank `< r` and `Ω_{i+1}` rules of all stages `i ≥ 1`).
4. Weakening, `HasOmega` preservation, inversions (`lit_false_elim`, `inv_and_left`, `inv_and_right`,
   `inv_or`, `inv_all0`, `inv_all1`), and uniform-height `tautology` (`towerOmega (2 * r + 1)`).
-/
set_option autoImplicit false

namespace BuchholzOrdinals.ProofTheory

open PALogic.Spec
open L2Logic
open BuchholzOrdinals
open BuchholzOrdinals.Ordinal

/-! ## 1. Pure `OT` Domain, Substitution, and `HasOmega` Helpers -/

theorem hasOmega_nonempty {a : OT} (h : HasOmega a) : a ≠ [] := by
  rintro rfl
  cases h

theorem hasOmega_dOm (b : OT) : HasOmega (dOm b) := rfl

theorem hasOmega_dNat {j : Nat} {b : OT} (hb : HasOmega b) : HasOmega (dNat j b) := by
  unfold HasOmega at hb ⊢
  simp [dNat, hasOmegaOT, hasOmegaP, hb]

theorem hasOmega_append_iff : (a b : OT) →
    hasOmegaOT (a ++ b) = (hasOmegaOT a || hasOmegaOT b)
  | [], _ => by simp [hasOmegaOT]
  | _ :: xs, b => by
    simp [hasOmegaOT, hasOmega_append_iff xs b, Bool.or_assoc]

theorem hasOmega_append_left [HydraRule] {a : OT} (b : OT) (ha : HasOmega a) : HasOmega (a ++ b) := by
  unfold HasOmega at ha ⊢
  rw [hasOmega_append_iff, ha, Bool.true_or]

theorem hasOmega_append_right [HydraRule] (a : OT) {b : OT} (hb : HasOmega b) : HasOmega (a ++ b) := by
  unfold HasOmega at hb ⊢
  rw [hasOmega_append_iff, hb, Bool.or_true]

theorem hasOmega_towerOmega : {d : Nat} → 1 ≤ d → HasOmega (towerOmega d)
  | _ + 1, _ => rfl

theorem towerOmega_nonempty [HydraRule] {d : Nat} (hd : 1 ≤ d) : towerOmega d ≠ [] :=
  hasOmega_nonempty (hasOmega_towerOmega hd)

theorem otDom_append_nonempty [HydraRule] : (A : OT) → {b : OT} → b ≠ [] → otDom (A ++ b) = otDom b
  | [], _, _ => rfl
  | [_], _ :: _, _ => by simp [otDom]
  | _ :: y :: ys, _, hb => by
    simp only [List.cons_append, otDom]
    exact otDom_append_nonempty (y :: ys) hb

theorem subTypedOT_append_nonempty (z : OT) : (A : OT) → {b : OT} → b ≠ [] →
    subTypedOT z (A ++ b) = A ++ subTypedOT z b
  | [], _, _ => rfl
  | [_], _ :: _, _ => by simp [subTypedOT]
  | a0 :: a1 :: as, b, hb => by
    change a0 :: subTypedOT z ((a1 :: as) ++ b) = a0 :: ((a1 :: as) ++ subTypedOT z b)
    rw [subTypedOT_append_nonempty z (a1 :: as) hb]

theorem otDom_nonempty_of_typed [HydraRule] {a : OT} {u : Nat} (h : otDom a = .typed u) : a ≠ [] := by
  rintro rfl
  cases h

theorem otDom_dOm_typed [HydraRule] {a : OT} {u : Nat} (hdom : otDom a = .typed u) :
    otDom (dOm a) = .typed u := by
  cases a with
  | nil => cases hdom
  | cons _ _ => simp [dOm, otDom, pDom, hdom]

theorem subTypedOT_dOm (z : OT) {a : OT} (ha : a ≠ []) :
    subTypedOT z (dOm a) = dOm (subTypedOT z a) := by
  cases a with
  | nil => exact absurd rfl ha
  | cons _ _ => rfl

theorem otDom_dNat_even_pass [HydraRule] (rules : OrdRules) {a : OT} {j i : Nat} (hi : i < j)
    (hdom : otDom a = .typed (2 * i)) :
    otDom (dNat (2 * j) a) = .typed (2 * i) :=
  rules.pDom_even_pass (otDom_nonempty_of_typed hdom) hdom hi

theorem otDom_dNat_even_capture [HydraRule] (rules : OrdRules) {a : OT} {j i : Nat} (hle : j ≤ i)
    (hdom : otDom a = .typed (2 * i)) :
    otDom (dNat (2 * j) a) = .fan2 :=
  rules.pDom_even_capture (otDom_nonempty_of_typed hdom) hdom hle

theorem subTypedOT_dNat (z : OT) (v0 : Nat) {a : OT} (ha : a ≠ []) :
    subTypedOT z (dNat v0 a) = dNat v0 (subTypedOT z a) := by
  cases a with
  | nil => exact absurd rfl ha
  | cons _ _ => rfl

theorem stepConstOT_dNat_even_nonbare [HydraRule] (rules : OrdRules) {a : OT} {j i : Nat} (hle : j ≤ i)
    (hdom : otDom a = .typed (2 * i)) (hne : subTypedOT [] a ≠ []) :
    stepConstOT (dNat (2 * j) a) =
      dNat (2 * j) (subTypedOT [.D (.fin (2 * i)) (subTypedOT [] a)] a) :=
  rules.stepConstP_even_nonbare (otDom_nonempty_of_typed hdom) hdom hle hne

theorem otDom_dNat_succ_zero [HydraRule] (u : Nat) : otDom (dNat (u + 1) []) = .typed u := rfl

theorem subTypedOT_dNat_succ_zero (z : OT) (u : Nat) :
    subTypedOT z (dNat (u + 1) []) = z := rfl

mutual
theorem hasOmegaP_of_subTyped_nil : (p : PTerm) →
    hasOmegaOT (subTypedP [] p) = true → hasOmegaP p = true
  | .D _ [], h => nomatch h
  | .D .omega (_ :: _), _ => rfl
  | .D (.fin _) (x :: xs), h => by
    simp only [subTypedP, hasOmegaOT, Bool.or_false, hasOmegaP] at h ⊢
    exact hasOmegaOT_of_subTyped_nil (x :: xs) h

theorem hasOmegaOT_of_subTyped_nil : (a : OT) →
    hasOmegaOT (subTypedOT [] a) = true → hasOmegaOT a = true
  | [], h => nomatch h
  | [x], h => by
    simp only [subTypedOT] at h
    simp [hasOmegaOT, hasOmegaP_of_subTyped_nil x h]
  | x :: y :: ys, h => by
    simp only [subTypedOT] at h
    have h' : hasOmegaP x = true ∨ hasOmegaOT (subTypedOT [] (y :: ys)) = true := by
      simpa [hasOmegaOT] using h
    have hgoal : hasOmegaP x = true ∨ hasOmegaOT (y :: ys) = true :=
      h'.imp id (hasOmegaOT_of_subTyped_nil (y :: ys))
    simpa [hasOmegaOT] using hgoal
end

theorem hasOmega_of_subTyped_nil [HydraRule] {a : OT} (h : HasOmega (subTypedOT [] a)) : HasOmega a :=
  hasOmegaOT_of_subTyped_nil a h

mutual
theorem hasOmegaP_subTyped_of_hasOmega {z : OT} (hz : HasOmega z) : (p : PTerm) →
    hasOmegaOT (subTypedP z p) = true
  | .D _ [] => hz
  | .D .omega (_ :: _) => rfl
  | .D (.fin _) (x :: xs) => by
    simp only [subTypedP, hasOmegaOT, Bool.or_false, hasOmegaP]
    exact hasOmegaOT_subTyped_of_hasOmega hz (x :: xs) (by simp)

theorem hasOmegaOT_subTyped_of_hasOmega {z : OT} (hz : HasOmega z) : (a : OT) → a ≠ [] →
    hasOmegaOT (subTypedOT z a) = true
  | [], ha => absurd rfl ha
  | [x], _ => hasOmegaP_subTyped_of_hasOmega hz x
  | _ :: y :: ys, _ => by
    simp only [subTypedOT, hasOmegaOT, Bool.or_eq_true]
    exact .inr (hasOmegaOT_subTyped_of_hasOmega hz (y :: ys) (by simp))
end

theorem hasOmega_subTyped_of_hasOmega [HydraRule] {z a : OT} (ha : a ≠ []) (hz : HasOmega z) :
    HasOmega (subTypedOT z a) :=
  hasOmegaOT_subTyped_of_hasOmega hz a ha

theorem inT0_dNat_zero (a : OT) : InT0 (dNat 0 a) := by
  intro p hp
  rcases List.mem_singleton.mp hp with rfl
  exact Nat.le_refl 0

theorem inT_dNat_self (u : Nat) (a : OT) : InT (.fin u) (dNat u a) := by
  intro p hp
  rcases List.mem_singleton.mp hp with rfl
  exact Nat.le_refl u

/-! ## 2. Derived `OrdRules` Comparison & `towerLadder` Lemmas -/

theorem ltK_one_dOm [HydraRule] (rules : OrdRules) {k : Nat} (hk : 1 ≤ k) :
    LtK k oneOT (dOm []) := by
  have h1 : LtK 1 oneOT (dOm []) :=
    LtK.stepOmega rfl (LeK.refl oneOT)
  exact rules.ltK_mono_k hk h1

theorem towerOmega_step_lt [HydraRule] (rules : OrdRules) (k d : Nat) :
    LtK k (towerOmega d) (towerOmega (d + 1)) := by
  induction d with
  | zero =>
    have hne : towerOmega 1 ≠ [] := by simp [towerOmega]
    simpa [towerOmega] using rules.ltK_append_nonempty [] hne
  | succ d' ih =>
    exact rules.ltK_D_mono .omega ih

theorem towerOmega_mono [HydraRule] (rules : OrdRules) (k : Nat) {d1 d2 : Nat} (h : d1 ≤ d2) :
    LeK k (towerOmega d1) (towerOmega d2) := by
  induction d2 with
  | zero =>
    have : d1 = 0 := by omega
    subst this; exact .refl _
  | succ d2' ih =>
    by_cases heq : d1 = d2' + 1
    · subst heq; exact .refl _
    · exact .lt (rules.ltK_of_leK_of_ltK (ih (by omega)) (towerOmega_step_lt rules k d2'))

theorem ltK_one_towerOmega [HydraRule] (rules : OrdRules) {k d : Nat} (hk : 1 ≤ k) (hd : 1 ≤ d) :
    LtK k oneOT (towerOmega d) :=
  rules.ltK_of_ltK_of_leK (ltK_one_dOm rules hk) (towerOmega_mono rules k hd)

theorem towerOmega_add_one_lt [HydraRule] (rules : OrdRules) {k d : Nat} (hk : 1 ≤ k) :
    LtK k (towerOmega d ++ oneOT) (towerOmega (d + 1)) := by
  cases d with
  | zero =>
    simpa [towerOmega, dOm] using ltK_one_dOm rules hk
  | succ d' =>
    have hone : LtK k oneOT (towerOmega (d' + 1)) :=
      ltK_one_towerOmega rules hk (by omega)
    have h1 : LtK k (towerOmega (d' + 1) ++ oneOT) (towerOmega (d' + 1) ++ towerOmega (d' + 1)) :=
      rules.ltK_add_left (towerOmega (d' + 1)) hone
    exact rules.ltK_of_ltK_of_leK h1 (.lt (rules.towerOmega_double_lt (by omega)))

theorem towerOmega_add_two_lt [HydraRule] (rules : OrdRules) {k d : Nat} (hk : 2 ≤ k) (hd : 1 ≤ d) :
    LtK k (towerOmega d ++ twoOT) (towerOmega (d + 1)) := by
  cases d with
  | zero => omega
  | succ d' =>
    have hne : [.D .omega (towerOmega d')] ≠ oneOT := by simp [oneOT]
    have h1 : LtK k (towerOmega (d' + 1) ++ twoOT) [.D .omega (towerOmega d' ++ oneOT)] :=
      rules.d_succ_pad .omega hk hne
    have h2 : LtK k [.D .omega (towerOmega d' ++ oneOT)] (towerOmega (d' + 2)) :=
      rules.ltK_D_mono .omega (towerOmega_add_one_lt rules (by omega))
    exact rules.ltK_of_ltK_of_leK h1 (.lt h2)

theorem dWrap_ne_oneOT [HydraRule] (v : Label) {b : OT} (hb : HasOmega b) : [.D v b] ≠ oneOT := by
  intro heq
  simp only [oneOT, List.cons.injEq, PTerm.D.injEq, and_true] at heq
  exact hasOmega_nonempty hb heq.2

theorem dWrap_add_one_lt [HydraRule] (rules : OrdRules) {k : Nat} (hk : 2 ≤ k) (v : Label)
    {b : OT} (hb : HasOmega b) :
    LtK k ([.D v b] ++ oneOT) [.D v (b ++ oneOT)] := by
  have h1 : LtK k ([.D v b] ++ oneOT) (([.D v b] ++ oneOT) ++ oneOT) :=
    rules.ltK_append_nonempty _ (by simp [oneOT])
  have heq : ([.D v b] ++ oneOT) ++ oneOT = [.D v b] ++ twoOT := by
    simp [oneOT, twoOT]
  rw [heq] at h1
  exact rules.ltK_of_ltK_of_leK h1 (.lt (rules.d_succ_pad v hk (dWrap_ne_oneOT v hb)))

theorem dWrap_add_two_lt [HydraRule] (rules : OrdRules) {k : Nat} (hk : 2 ≤ k) (v : Label)
    {b : OT} (hb : HasOmega b) :
    LtK k ([.D v b] ++ twoOT) [.D v (b ++ twoOT)] := by
  have h1 : LtK k ([.D v b] ++ twoOT) [.D v (b ++ oneOT)] :=
    rules.d_succ_pad v hk (dWrap_ne_oneOT v hb)
  have hsub : LtK k (b ++ oneOT) ((b ++ oneOT) ++ oneOT) :=
    rules.ltK_append_nonempty (b ++ oneOT) (by simp [oneOT])
  have heq : (b ++ oneOT) ++ oneOT = b ++ twoOT := by
    simp [oneOT, twoOT, List.append_assoc]
  rw [heq] at hsub
  exact rules.ltK_of_ltK_of_leK h1 (.lt (rules.ltK_D_mono v hsub))

/-- `N`-guarded iteration ladder `dOm (towerOmega r ++ dNat j [])` (`r ≥ 1`). -/
def towerLadder (r j : Nat) : OT :=
  dOm (towerOmega r ++ dNat j [])

theorem hasOmega_towerLadder (r j : Nat) : HasOmega (towerLadder r j) := rfl

theorem towerOmega_lt_towerLadder [HydraRule] (rules : OrdRules) (k : Nat) {r : Nat} (hr : 1 ≤ r) (j : Nat) :
    LtK k (towerOmega r) (towerLadder r j) := by
  cases r with
  | zero => omega
  | succ r' =>
    have h1 : LtK k (towerOmega r') (towerOmega (r' + 1)) :=
      towerOmega_step_lt rules k r'
    have h2 : LtK k (towerOmega (r' + 1)) (towerOmega (r' + 1) ++ dNat j []) :=
      rules.ltK_append_nonempty _ (by simp [dNat])
    exact rules.ltK_D_mono .omega (rules.ltK_of_ltK_of_leK h1 (.lt h2))

theorem towerLadder_step_lt [HydraRule] (rules : OrdRules) {k r j : Nat}
    (hk : 2 ≤ k) (hr : 1 ≤ r) (hj : 1 ≤ j) :
    LtK k (towerLadder r j ++ towerOmega r) (towerLadder r (j + 1)) := by
  have h_le_self : LeK k (towerOmega r) (towerLadder r j) :=
    .lt (towerOmega_lt_towerLadder rules k hr j)
  have h1 : LeK k (towerLadder r j ++ towerOmega r) (towerLadder r j ++ towerLadder r j) :=
    rules.leK_add_left (towerLadder r j) h_le_self
  have h2 : LtK k (towerLadder r j ++ towerLadder r j)
      (dOm ((towerOmega r ++ dNat j []) ++ oneOT)) :=
    rules.d_succ_two_copies k .omega (towerOmega r ++ dNat j [])
  have h3_inner : LtK k ((towerOmega r ++ dNat j []) ++ oneOT)
      ((towerOmega r ++ dNat j []) ++ twoOT) := by
    have h : LtK k ((towerOmega r ++ dNat j []) ++ oneOT)
        (((towerOmega r ++ dNat j []) ++ oneOT) ++ oneOT) :=
      rules.ltK_append_nonempty ((towerOmega r ++ dNat j []) ++ oneOT) (b := oneOT)
        (by simp [oneOT])
    simpa [oneOT, twoOT, List.append_assoc] using h
  have h4_inner : LtK k (towerOmega r ++ dNat j [] ++ twoOT)
      (towerOmega r ++ dNat (j + 1) []) :=
    rules.grade_ladder_pad hk hj (towerOmega_nonempty hr)
  have h34 : LtK k (dOm ((towerOmega r ++ dNat j []) ++ oneOT)) (towerLadder r (j + 1)) :=
    rules.ltK_D_mono .omega (rules.ltK_of_ltK_of_leK h3_inner (.lt h4_inner))
  exact rules.ltK_of_leK_of_ltK h1 (rules.ltK_of_ltK_of_leK h2 (.lt h34))

theorem towerLadder_cap_lt [HydraRule] (rules : OrdRules) {k r m : Nat}
    (hr : 1 ≤ r) (hm : m + 2 ≤ k) :
    LtK k (towerLadder r (m + 1)) (towerOmega (r + 2)) := by
  have h1 : LtK k (towerOmega r ++ dNat (m + 1) []) (towerOmega r ++ dOm []) :=
    rules.omega_promote (towerOmega r) hm
  have hdOm_le : LeK k (dOm []) (towerOmega r) :=
    towerOmega_mono rules k hr
  have h2 : LeK k (towerOmega r ++ dOm []) (towerOmega r ++ towerOmega r) :=
    rules.leK_add_left (towerOmega r) hdOm_le
  have h3 : LtK k (towerOmega r ++ towerOmega r) (towerOmega (r + 1)) :=
    rules.towerOmega_double_lt hr
  have h_inner : LtK k (towerOmega r ++ dNat (m + 1) []) (towerOmega (r + 1)) :=
    rules.ltK_of_ltK_of_leK h1 (.lt (rules.ltK_of_leK_of_ltK h2 h3))
  exact rules.ltK_D_mono .omega h_inner

/-! ## 3. Sequent Negative-Guard Budget `seqK` and Context Inclusion `SubCtx` -/

def maxNegGuard : List InfForm → Nat
  | [] => 0
  | .guardN false j :: Γ => max (2 * j + 2) (maxNegGuard Γ)
  | _ :: Γ => maxNegGuard Γ

def seqK (K : Nat) (Γ : List InfForm) : Nat :=
  max K (maxNegGuard Γ)

abbrev SubCtx (Γ Δ : List InfForm) : Prop := ∀ X : InfForm, X ∈ Γ → X ∈ Δ

theorem SubCtx.refl (Γ : List InfForm) : SubCtx Γ Γ := fun _ h => h

theorem SubCtx.trans {Γ1 Γ2 Γ3 : List InfForm} (h12 : SubCtx Γ1 Γ2) (h23 : SubCtx Γ2 Γ3) :
    SubCtx Γ1 Γ3 := fun X hX => h23 X (h12 X hX)

theorem SubCtx.cons {Γ Δ : List InfForm} (A : InfForm) (h : SubCtx Γ Δ) :
    SubCtx (A :: Γ) (A :: Δ) := by
  intro X hX
  rcases List.mem_cons.mp hX with rfl | hm
  · exact List.mem_cons_self
  · exact List.mem_cons_of_mem _ (h X hm)

theorem SubCtx.cons2 [HydraRule] {Γ Δ : List InfForm} (A B : InfForm) (h : SubCtx Γ Δ) :
    SubCtx (A :: B :: Γ) (A :: B :: Δ) :=
  SubCtx.cons A (SubCtx.cons B h)

theorem SubCtx.append_left (Ξ : List InfForm) {Γ Δ : List InfForm} (h : SubCtx Γ Δ) :
    SubCtx (Ξ ++ Γ) (Ξ ++ Δ) := by
  intro X hX
  rcases List.mem_append.mp hX with hl | hr
  · exact List.mem_append_left _ hl
  · exact List.mem_append_right _ (h X hr)

theorem SubCtx.append_right {Γ Δ : List InfForm} (Ξ : List InfForm) (h : SubCtx Γ Δ) :
    SubCtx (Γ ++ Ξ) (Δ ++ Ξ) := by
  intro X hX
  rcases List.mem_append.mp hX with hl | hr
  · exact List.mem_append_left _ (h X hl)
  · exact List.mem_append_right _ hr

theorem le_seqK_left (K : Nat) (Γ : List InfForm) : K ≤ seqK K Γ :=
  Nat.le_max_left _ _

theorem mem_negGuard_le_maxNegGuard {j : Nat} {Γ : List InfForm}
    (h : .guardN false j ∈ Γ) : 2 * j + 2 ≤ maxNegGuard Γ := by
  induction Γ with
  | nil => nomatch h
  | cons hd tl ih =>
    rcases List.mem_cons.mp h with rfl | hm
    · simp [maxNegGuard, Nat.le_max_left]
    · have ih_tl := ih hm
      cases hd with
      | guardN pos m =>
        cases pos <;> simp [maxNegGuard] <;> omega
      | _ => simp [maxNegGuard, ih_tl]

theorem mem_negGuard_le_seqK [HydraRule] (K : Nat) {j : Nat} {Γ : List InfForm}
    (h : .guardN false j ∈ Γ) : 2 * j + 2 ≤ seqK K Γ :=
  Nat.le_trans (mem_negGuard_le_maxNegGuard h) (Nat.le_max_right K _)

theorem maxNegGuard_mono [HydraRule] {Γ Δ : List InfForm} (hsub : SubCtx Γ Δ) :
    maxNegGuard Γ ≤ maxNegGuard Δ := by
  induction Γ with
  | nil => exact Nat.zero_le _
  | cons hd tl ih =>
    have ih_tl := ih (fun X hX => hsub X (List.mem_cons_of_mem _ hX))
    cases hd with
    | guardN pos j =>
      cases pos with
      | true => simpa [maxNegGuard] using ih_tl
      | false =>
        simp only [maxNegGuard]
        exact Nat.max_le.mpr ⟨mem_negGuard_le_maxNegGuard (hsub _ List.mem_cons_self), ih_tl⟩
    | _ => simpa [maxNegGuard] using ih_tl

theorem seqK_mono [HydraRule] {K1 K2 : Nat} {Γ Δ : List InfForm} (hK : K1 ≤ K2) (hsub : SubCtx Γ Δ) :
    seqK K1 Γ ≤ seqK K2 Δ :=
  Nat.max_le.mpr ⟨Nat.le_trans hK (Nat.le_max_left _ _),
    Nat.le_trans (maxNegGuard_mono hsub) (Nat.le_max_right _ _)⟩

theorem seqK_cons_ge [HydraRule] (K : Nat) (A : InfForm) (Γ : List InfForm) :
    seqK K Γ ≤ seqK K (A :: Γ) :=
  seqK_mono (Nat.le_refl K) (fun _ h => List.mem_cons_of_mem A h)

def IsNonNegGuard : InfForm → Prop
  | .guardN false _ => False
  | _ => True

@[simp] theorem seqK_cons_nonNegGuard (K : Nat) {P : InfForm} (hP : IsNonNegGuard P)
    (Γ : List InfForm) : seqK K (P :: Γ) = seqK K Γ := by
  cases P with
  | guardN pos _ =>
    cases pos with
    | true => rfl
    | false => nomatch hP
  | _ => rfl

/-! ## 4. Stage-Stratified `CFProof` and Full `InfProof` -/

inductive CFProofStep [HydraRule] (m : Nat)
    (prev : (i : Nat) → i < m → OT → Nat → List InfForm → Prop) :
    OT → Nat → List InfForm → Prop where
  | axLit {a : OT} {K : Nat} {Γ : List InfForm} :
      HasOmega a →
      InfForm.lit true ∈ Γ →
      CFProofStep m prev a K Γ
  | axAtom {a : OT} {K : Nat} {S : SetCode} {e : Elem} {Γ : List InfForm} :
      HasOmega a →
      InfForm.atomP true S e ∈ Γ →
      InfForm.atomP false S e ∈ Γ →
      CFProofStep m prev a K Γ
  | axN0 {a : OT} {K : Nat} {Γ : List InfForm} :
      HasOmega a →
      InfForm.guardN true 0 ∈ Γ →
      CFProofStep m prev a K Γ
  | axN {a : OT} {K j : Nat} {Γ : List InfForm} :
      HasOmega a →
      InfForm.guardN true j ∈ Γ →
      InfForm.guardN false j ∈ Γ →
      CFProofStep m prev a K Γ
  | stepN {a b : OT} {K j : Nat} {Γ : List InfForm} :
      InfForm.guardN true (j + 1) ∈ Γ →
      LeK (seqK K Γ) (b ++ twoOT) a →
      CFProofStep m prev b K (.guardN true j :: Γ) →
      CFProofStep m prev a K Γ
  | stepP {a b : OT} {K : Nat} {S : SetCode} {e : Elem} {Γ : List InfForm} :
      InfForm.atomP true S e ∈ Γ →
      LeK (seqK K Γ) (b ++ twoOT) a →
      CFProofStep m prev b K (unfoldSetCode S e :: Γ) →
      CFProofStep m prev a K Γ
  | and {a b b1 b2 : OT} {K : Nat} {A B : InfForm} {Γ : List InfForm} :
      InfForm.and A B ∈ Γ →
      HasOmega b →
      LeK (seqK K (A :: Γ)) b1 b →
      LeK (seqK K (B :: Γ)) b2 b →
      LeK (seqK K Γ) (b ++ oneOT) a →
      CFProofStep m prev b1 K (A :: Γ) →
      CFProofStep m prev b2 K (B :: Γ) →
      CFProofStep m prev a K Γ
  | or {a b : OT} {K : Nat} {A B : InfForm} {Γ : List InfForm} :
      InfForm.or A B ∈ Γ →
      LeK (seqK K Γ) (b ++ oneOT) a →
      CFProofStep m prev b K (A :: B :: Γ) →
      CFProofStep m prev a K Γ
  | all0 {a : OT} {b : Nat → OT} {K : Nat} {f : Nat → InfForm} {Γ : List InfForm} :
      InfForm.all0 f ∈ Γ →
      (∀ n : Nat, LeK (seqK K (f n :: Γ)) (b n ++ oneOT) a) →
      (∀ n : Nat, CFProofStep m prev (b n) K (f n :: Γ)) →
      CFProofStep m prev a K Γ
  | ex0 {a b : OT} {K n : Nat} {f : Nat → InfForm} {Γ : List InfForm} :
      InfForm.ex0 f ∈ Γ →
      LeK (seqK K Γ) (b ++ oneOT) a →
      CFProofStep m prev b K (f n :: Γ) →
      CFProofStep m prev a K Γ
  | all1 {a : OT} {b : SetCode → OT} {K : Nat} {F : SetCode → InfForm} {Γ : List InfForm} :
      InfForm.all1 F ∈ Γ →
      (∀ S : SetCode, LeK (seqK K (F S :: Γ)) (b S ++ oneOT) a) →
      (∀ S : SetCode, CFProofStep m prev (b S) K (F S :: Γ)) →
      CFProofStep m prev a K Γ
  | ex1 {a b : OT} {K : Nat} {S : SetCode} {F : SetCode → InfForm} {Γ : List InfForm} :
      InfForm.ex1 F ∈ Γ →
      LeK (seqK K Γ) (b ++ oneOT) a →
      CFProofStep m prev b K (F S :: Γ) →
      CFProofStep m prev a K Γ
  | cutN {a b b1 b2 : OT} {K j : Nat} {Γ : List InfForm} :
      HasOmega b →
      LeK (seqK K Γ) b1 b →
      LeK (seqK K (.guardN false j :: Γ)) b2 b →
      LeK (seqK K Γ) (b ++ oneOT) a →
      CFProofStep m prev b1 K (.guardN true j :: Γ) →
      CFProofStep m prev b2 K (.guardN false j :: Γ) →
      CFProofStep m prev a K Γ
  | sub {a b : OT} {K : Nat} {Γ : List InfForm} :
      LeK (seqK K Γ) b a →
      CFProofStep m prev b K Γ →
      CFProofStep m prev a K Γ
  | omegaRule {a : OT} {K i : Nat} (hi : i < m) (hi_pos : 1 ≤ i)
      {Δ Γ : List InfForm} :
      otDom a = .typed (2 * i) →
      HasOmega (subTypedOT [] a) →
      (∀ F ∈ Δ, IsPos i F) →
      CFProofStep m prev (subTypedOT [] a) K (Δ ++ Γ) →
      (∀ (z : OT) (Ξ : List InfForm) (K' : Nat),
        K ≤ K' →
        InT (.fin (2 * i)) z →
        HasOmega z →
        (∀ F ∈ Ξ, IsPos i F) →
        prev i hi z K' (Δ ++ Ξ) →
        CFProofStep m prev (subTypedOT z a) K' (Γ ++ Ξ)) →
      CFProofStep m prev a K Γ

def CFProof [HydraRule] (m : Nat) : OT → Nat → List InfForm → Prop :=
  CFProofStep m (fun i _ => CFProof i)
termination_by m

theorem CFProof_def [HydraRule] (m : Nat) :
    CFProof m = CFProofStep m (fun i _ => CFProof i) := by
  rw [CFProof]

/-- Full infinitary Tait calculus with cuts of rank `< r` and all `Ω_{i+1}` rules (`i ≥ 1`). -/
inductive InfProof [HydraRule] (r : Nat) : OT → Nat → List InfForm → Prop where
  | axLit {a : OT} {K : Nat} {Γ : List InfForm} :
      HasOmega a →
      InfForm.lit true ∈ Γ →
      InfProof r a K Γ
  | axAtom {a : OT} {K : Nat} {S : SetCode} {e : Elem} {Γ : List InfForm} :
      HasOmega a →
      InfForm.atomP true S e ∈ Γ →
      InfForm.atomP false S e ∈ Γ →
      InfProof r a K Γ
  | axN0 {a : OT} {K : Nat} {Γ : List InfForm} :
      HasOmega a →
      InfForm.guardN true 0 ∈ Γ →
      InfProof r a K Γ
  | axN {a : OT} {K j : Nat} {Γ : List InfForm} :
      HasOmega a →
      InfForm.guardN true j ∈ Γ →
      InfForm.guardN false j ∈ Γ →
      InfProof r a K Γ
  | stepN {a b : OT} {K j : Nat} {Γ : List InfForm} :
      InfForm.guardN true (j + 1) ∈ Γ →
      LeK (seqK K Γ) (b ++ twoOT) a →
      InfProof r b K (.guardN true j :: Γ) →
      InfProof r a K Γ
  | stepP {a b : OT} {K : Nat} {S : SetCode} {e : Elem} {Γ : List InfForm} :
      InfForm.atomP true S e ∈ Γ →
      LeK (seqK K Γ) (b ++ twoOT) a →
      InfProof r b K (unfoldSetCode S e :: Γ) →
      InfProof r a K Γ
  | and {a b b1 b2 : OT} {K : Nat} {A B : InfForm} {Γ : List InfForm} :
      InfForm.and A B ∈ Γ →
      HasOmega b →
      LeK (seqK K (A :: Γ)) b1 b →
      LeK (seqK K (B :: Γ)) b2 b →
      LeK (seqK K Γ) (b ++ oneOT) a →
      InfProof r b1 K (A :: Γ) →
      InfProof r b2 K (B :: Γ) →
      InfProof r a K Γ
  | or {a b : OT} {K : Nat} {A B : InfForm} {Γ : List InfForm} :
      InfForm.or A B ∈ Γ →
      LeK (seqK K Γ) (b ++ oneOT) a →
      InfProof r b K (A :: B :: Γ) →
      InfProof r a K Γ
  | all0 {a : OT} {b : Nat → OT} {K : Nat} {f : Nat → InfForm} {Γ : List InfForm} :
      InfForm.all0 f ∈ Γ →
      (∀ n : Nat, LeK (seqK K (f n :: Γ)) (b n ++ oneOT) a) →
      (∀ n : Nat, InfProof r (b n) K (f n :: Γ)) →
      InfProof r a K Γ
  | ex0 {a b : OT} {K n : Nat} {f : Nat → InfForm} {Γ : List InfForm} :
      InfForm.ex0 f ∈ Γ →
      LeK (seqK K Γ) (b ++ oneOT) a →
      InfProof r b K (f n :: Γ) →
      InfProof r a K Γ
  | all1 {a : OT} {b : SetCode → OT} {K : Nat} {F : SetCode → InfForm} {Γ : List InfForm} :
      InfForm.all1 F ∈ Γ →
      (∀ S : SetCode, LeK (seqK K (F S :: Γ)) (b S ++ oneOT) a) →
      (∀ S : SetCode, InfProof r (b S) K (F S :: Γ)) →
      InfProof r a K Γ
  | ex1 {a b : OT} {K : Nat} {S : SetCode} {F : SetCode → InfForm} {Γ : List InfForm} :
      InfForm.ex1 F ∈ Γ →
      LeK (seqK K Γ) (b ++ oneOT) a →
      InfProof r b K (F S :: Γ) →
      InfProof r a K Γ
  | cutN {a b b1 b2 : OT} {K j : Nat} {Γ : List InfForm} :
      HasOmega b →
      LeK (seqK K Γ) b1 b →
      LeK (seqK K (.guardN false j :: Γ)) b2 b →
      LeK (seqK K Γ) (b ++ oneOT) a →
      InfProof r b1 K (.guardN true j :: Γ) →
      InfProof r b2 K (.guardN false j :: Γ) →
      InfProof r a K Γ
  | cut {a b b1 b2 : OT} {r' K : Nat} {A : InfForm} {Γ : List InfForm} :
      r' < r →
      RankLe r' A →
      HasOmega b →
      LeK (seqK K (A :: Γ)) b1 b →
      LeK (seqK K (A.neg :: Γ)) b2 b →
      LeK (seqK K Γ) (b ++ oneOT) a →
      InfProof r b1 K (A :: Γ) →
      InfProof r b2 K (A.neg :: Γ) →
      InfProof r a K Γ
  | sub {a b : OT} {K : Nat} {Γ : List InfForm} :
      LeK (seqK K Γ) b a →
      InfProof r b K Γ →
      InfProof r a K Γ
  | omegaRule {a : OT} {K i : Nat} (hi_pos : 1 ≤ i)
      {Δ Γ : List InfForm} :
      otDom a = .typed (2 * i) →
      HasOmega (subTypedOT [] a) →
      (∀ F ∈ Δ, IsPos i F) →
      InfProof r (subTypedOT [] a) K (Δ ++ Γ) →
      (∀ (z : OT) (Ξ : List InfForm) (K' : Nat),
        K ≤ K' →
        InT (.fin (2 * i)) z →
        HasOmega z →
        (∀ F ∈ Ξ, IsPos i F) →
        CFProof i z K' (Δ ++ Ξ) →
        InfProof r (subTypedOT z a) K' (Γ ++ Ξ)) →
      InfProof r a K Γ

/-! ## 5. `HasOmega` Preservation and Weakening for `CFProof` and `InfProof` -/

theorem hasOmega_cfProofStep [HydraRule] (rules : OrdRules) {m : Nat}
    {prev : (i : Nat) → i < m → OT → Nat → List InfForm → Prop}
    {a : OT} {K : Nat} {Γ : List InfForm}
    (hd : CFProofStep m prev a K Γ) : HasOmega a := by
  induction hd with
  | axLit ha _ => exact ha
  | axAtom ha _ _ => exact ha
  | axN0 ha _ => exact ha
  | axN ha _ _ => exact ha
  | stepN _ hle _ ih => exact rules.hasOmega_of_leK hle (hasOmega_append_left _ ih)
  | stepP _ hle _ ih => exact rules.hasOmega_of_leK hle (hasOmega_append_left _ ih)
  | and _ hb _ _ hle _ _ _ _ => exact rules.hasOmega_of_leK hle (hasOmega_append_left _ hb)
  | or _ hle _ ih => exact rules.hasOmega_of_leK hle (hasOmega_append_left _ ih)
  | all0 _ hle _ ih => exact rules.hasOmega_of_leK (hle 0) (hasOmega_append_left _ (ih 0))
  | ex0 _ hle _ ih => exact rules.hasOmega_of_leK hle (hasOmega_append_left _ ih)
  | all1 _ hle _ ih => exact rules.hasOmega_of_leK (hle .empty) (hasOmega_append_left _ (ih .empty))
  | ex1 _ hle _ ih => exact rules.hasOmega_of_leK hle (hasOmega_append_left _ ih)
  | cutN hb _ _ hle _ _ _ _ => exact rules.hasOmega_of_leK hle (hasOmega_append_left _ hb)
  | sub hle _ ih => exact rules.hasOmega_of_leK hle ih
  | omegaRule _ _ _ hOm0 _ _ _ _ _ => exact hasOmega_of_subTyped_nil hOm0

theorem hasOmega_cfProof [HydraRule] (rules : OrdRules) {m : Nat} {a : OT} {K : Nat} {Γ : List InfForm}
    (hd : CFProof m a K Γ) : HasOmega a := by
  rw [CFProof_def] at hd
  exact hasOmega_cfProofStep rules hd

theorem hasOmega_infProof [HydraRule] (rules : OrdRules) {r : Nat} {a : OT} {K : Nat} {Γ : List InfForm}
    (hd : InfProof r a K Γ) : HasOmega a := by
  induction hd with
  | axLit ha _ => exact ha
  | axAtom ha _ _ => exact ha
  | axN0 ha _ => exact ha
  | axN ha _ _ => exact ha
  | stepN _ hle _ ih => exact rules.hasOmega_of_leK hle (hasOmega_append_left _ ih)
  | stepP _ hle _ ih => exact rules.hasOmega_of_leK hle (hasOmega_append_left _ ih)
  | and _ hb _ _ hle _ _ _ _ => exact rules.hasOmega_of_leK hle (hasOmega_append_left _ hb)
  | or _ hle _ ih => exact rules.hasOmega_of_leK hle (hasOmega_append_left _ ih)
  | all0 _ hle _ ih => exact rules.hasOmega_of_leK (hle 0) (hasOmega_append_left _ (ih 0))
  | ex0 _ hle _ ih => exact rules.hasOmega_of_leK hle (hasOmega_append_left _ ih)
  | all1 _ hle _ ih => exact rules.hasOmega_of_leK (hle .empty) (hasOmega_append_left _ (ih .empty))
  | ex1 _ hle _ ih => exact rules.hasOmega_of_leK hle (hasOmega_append_left _ ih)
  | cutN hb _ _ hle _ _ _ _ => exact rules.hasOmega_of_leK hle (hasOmega_append_left _ hb)
  | cut _ _ hb _ _ hle _ _ _ _ => exact rules.hasOmega_of_leK hle (hasOmega_append_left _ hb)
  | sub hle _ ih => exact rules.hasOmega_of_leK hle ih
  | omegaRule _ _ hOm0 _ _ _ _ _ => exact hasOmega_of_subTyped_nil hOm0

theorem weaken_cfProofStep [HydraRule] (rules : OrdRules) {m : Nat}
    {prev : (i : Nat) → i < m → OT → Nat → List InfForm → Prop}
    {a : OT} {K1 K2 : Nat} {Γ1 Γ2 : List InfForm}
    (hd : CFProofStep m prev a K1 Γ1) (hK : K1 ≤ K2) (hsub : SubCtx Γ1 Γ2) :
    CFProofStep m prev a K2 Γ2 := by
  induction hd generalizing K2 Γ2 with
  | axLit ha hm => exact .axLit ha (hsub _ hm)
  | axAtom ha hp hn => exact .axAtom ha (hsub _ hp) (hsub _ hn)
  | axN0 ha hm => exact .axN0 ha (hsub _ hm)
  | axN ha hp hn => exact .axN ha (hsub _ hp) (hsub _ hn)
  | stepN hm hle _ ih =>
    exact .stepN (hsub _ hm) (rules.leK_mono_k (seqK_mono hK hsub) hle)
      (ih hK (hsub.cons _))
  | stepP hm hle _ ih =>
    exact .stepP (hsub _ hm) (rules.leK_mono_k (seqK_mono hK hsub) hle)
      (ih hK (hsub.cons _))
  | and hm hb hle1 hle2 hle _ _ ih1 ih2 =>
    exact .and (hsub _ hm) hb
      (rules.leK_mono_k (seqK_mono hK (hsub.cons _)) hle1)
      (rules.leK_mono_k (seqK_mono hK (hsub.cons _)) hle2)
      (rules.leK_mono_k (seqK_mono hK hsub) hle)
      (ih1 hK (hsub.cons _)) (ih2 hK (hsub.cons _))
  | or hm hle _ ih =>
    exact .or (hsub _ hm) (rules.leK_mono_k (seqK_mono hK hsub) hle)
      (ih hK (hsub.cons2 _ _))
  | all0 hm hle _ ih =>
    exact .all0 (hsub _ hm)
      (fun n => rules.leK_mono_k (seqK_mono hK (hsub.cons _)) (hle n))
      (fun n => ih n hK (hsub.cons _))
  | ex0 hm hle _ ih =>
    exact .ex0 (hsub _ hm) (rules.leK_mono_k (seqK_mono hK hsub) hle)
      (ih hK (hsub.cons _))
  | all1 hm hle _ ih =>
    exact .all1 (hsub _ hm)
      (fun S => rules.leK_mono_k (seqK_mono hK (hsub.cons _)) (hle S))
      (fun S => ih S hK (hsub.cons _))
  | ex1 hm hle _ ih =>
    exact .ex1 (hsub _ hm) (rules.leK_mono_k (seqK_mono hK hsub) hle)
      (ih hK (hsub.cons _))
  | cutN hb hle1 hle2 hle _ _ ih1 ih2 =>
    exact .cutN hb
      (rules.leK_mono_k (seqK_mono hK hsub) hle1)
      (rules.leK_mono_k (seqK_mono hK (hsub.cons _)) hle2)
      (rules.leK_mono_k (seqK_mono hK hsub) hle)
      (ih1 hK (hsub.cons _)) (ih2 hK (hsub.cons _))
  | sub hle _ ih =>
    exact .sub (rules.leK_mono_k (seqK_mono hK hsub) hle) (ih hK hsub)
  | omegaRule hi hip hdom hOm hΔ _ _ ih_maj ih_min =>
    exact .omegaRule hi hip hdom hOm hΔ
      (ih_maj hK (SubCtx.append_left _ hsub))
      (fun z Ξ K' hK' hIn hOz hΞ hprev =>
        ih_min z Ξ K' (Nat.le_trans hK hK') hIn hOz hΞ hprev
          (Nat.le_refl K') (SubCtx.append_right Ξ hsub))

theorem weaken_cfProof [HydraRule] (rules : OrdRules) {m : Nat} {a : OT} {K1 K2 : Nat} {Γ1 Γ2 : List InfForm}
    (hd : CFProof m a K1 Γ1) (hK : K1 ≤ K2) (hsub : SubCtx Γ1 Γ2) :
    CFProof m a K2 Γ2 := by
  rw [CFProof_def] at hd ⊢
  exact weaken_cfProofStep rules hd hK hsub

theorem weaken_infProof [HydraRule] (rules : OrdRules) {r1 r2 : Nat} {a : OT} {K1 K2 : Nat}
    {Γ1 Γ2 : List InfForm}
    (hd : InfProof r1 a K1 Γ1) (hr : r1 ≤ r2) (hK : K1 ≤ K2) (hsub : SubCtx Γ1 Γ2) :
    InfProof r2 a K2 Γ2 := by
  induction hd generalizing K2 Γ2 with
  | axLit ha hm => exact .axLit ha (hsub _ hm)
  | axAtom ha hp hn => exact .axAtom ha (hsub _ hp) (hsub _ hn)
  | axN0 ha hm => exact .axN0 ha (hsub _ hm)
  | axN ha hp hn => exact .axN ha (hsub _ hp) (hsub _ hn)
  | stepN hm hle _ ih =>
    exact .stepN (hsub _ hm) (rules.leK_mono_k (seqK_mono hK hsub) hle)
      (ih hK (hsub.cons _))
  | stepP hm hle _ ih =>
    exact .stepP (hsub _ hm) (rules.leK_mono_k (seqK_mono hK hsub) hle)
      (ih hK (hsub.cons _))
  | and hm hb hle1 hle2 hle _ _ ih1 ih2 =>
    exact .and (hsub _ hm) hb
      (rules.leK_mono_k (seqK_mono hK (hsub.cons _)) hle1)
      (rules.leK_mono_k (seqK_mono hK (hsub.cons _)) hle2)
      (rules.leK_mono_k (seqK_mono hK hsub) hle)
      (ih1 hK (hsub.cons _)) (ih2 hK (hsub.cons _))
  | or hm hle _ ih =>
    exact .or (hsub _ hm) (rules.leK_mono_k (seqK_mono hK hsub) hle)
      (ih hK (hsub.cons2 _ _))
  | all0 hm hle _ ih =>
    exact .all0 (hsub _ hm)
      (fun n => rules.leK_mono_k (seqK_mono hK (hsub.cons _)) (hle n))
      (fun n => ih n hK (hsub.cons _))
  | ex0 hm hle _ ih =>
    exact .ex0 (hsub _ hm) (rules.leK_mono_k (seqK_mono hK hsub) hle)
      (ih hK (hsub.cons _))
  | all1 hm hle _ ih =>
    exact .all1 (hsub _ hm)
      (fun S => rules.leK_mono_k (seqK_mono hK (hsub.cons _)) (hle S))
      (fun S => ih S hK (hsub.cons _))
  | ex1 hm hle _ ih =>
    exact .ex1 (hsub _ hm) (rules.leK_mono_k (seqK_mono hK hsub) hle)
      (ih hK (hsub.cons _))
  | cutN hb hle1 hle2 hle _ _ ih1 ih2 =>
    exact .cutN hb
      (rules.leK_mono_k (seqK_mono hK hsub) hle1)
      (rules.leK_mono_k (seqK_mono hK (hsub.cons _)) hle2)
      (rules.leK_mono_k (seqK_mono hK hsub) hle)
      (ih1 hK (hsub.cons _)) (ih2 hK (hsub.cons _))
  | cut hr' hrl hb hle1 hle2 hle _ _ ih1 ih2 =>
    exact .cut (Nat.lt_of_lt_of_le hr' hr) hrl hb
      (rules.leK_mono_k (seqK_mono hK (hsub.cons _)) hle1)
      (rules.leK_mono_k (seqK_mono hK (hsub.cons _)) hle2)
      (rules.leK_mono_k (seqK_mono hK hsub) hle)
      (ih1 hK (hsub.cons _)) (ih2 hK (hsub.cons _))
  | sub hle _ ih =>
    exact .sub (rules.leK_mono_k (seqK_mono hK hsub) hle) (ih hK hsub)
  | omegaRule hip hdom hOm hΔ _ _ ih_maj ih_min =>
    exact .omegaRule hip hdom hOm hΔ
      (ih_maj hK (SubCtx.append_left _ hsub))
      (fun z Ξ K' hK' hIn hOz hΞ hcf =>
        ih_min z Ξ K' (Nat.le_trans hK hK') hIn hOz hΞ hcf
          (Nat.le_refl K') (SubCtx.append_right Ξ hsub))

theorem weaken_ctx [HydraRule] (rules : OrdRules) {r : Nat} {a : OT} {K : Nat} {Γ Δ : List InfForm}
    (hd : InfProof r a K Γ) (hsub : SubCtx Γ Δ) : InfProof r a K Δ :=
  weaken_infProof rules hd (Nat.le_refl r) (Nat.le_refl K) hsub

theorem weaken_K [HydraRule] (rules : OrdRules) {r : Nat} {a : OT} {K1 K2 : Nat} {Γ : List InfForm}
    (hd : InfProof r a K1 Γ) (hK : K1 ≤ K2) : InfProof r a K2 Γ :=
  weaken_infProof rules hd (Nat.le_refl r) hK (SubCtx.refl Γ)

theorem weaken_rank [HydraRule] (rules : OrdRules) {r1 r2 : Nat} {a : OT} {K : Nat} {Γ : List InfForm}
    (hd : InfProof r1 a K Γ) (hr : r1 ≤ r2) : InfProof r2 a K Γ :=
  weaken_infProof rules hd hr (Nat.le_refl K) (SubCtx.refl Γ)

theorem cfProof_to_infProof [HydraRule] (r : Nat) : {m : Nat} → {a : OT} → {K : Nat} → {Γ : List InfForm} →
    CFProof m a K Γ → InfProof r a K Γ := fun {m a K Γ} hd => by
  rw [CFProof_def] at hd
  induction hd with
  | axLit ha hm => exact .axLit ha hm
  | axAtom ha hp hn => exact .axAtom ha hp hn
  | axN0 ha hm => exact .axN0 ha hm
  | axN ha hp hn => exact .axN ha hp hn
  | stepN hm hle _ ih => exact .stepN hm hle ih
  | stepP hm hle _ ih => exact .stepP hm hle ih
  | and hm hb hle1 hle2 hle _ _ ih1 ih2 => exact .and hm hb hle1 hle2 hle ih1 ih2
  | or hm hle _ ih => exact .or hm hle ih
  | all0 hm hle _ ih => exact .all0 hm hle ih
  | ex0 hm hle _ ih => exact .ex0 hm hle ih
  | all1 hm hle _ ih => exact .all1 hm hle ih
  | ex1 hm hle _ ih => exact .ex1 hm hle ih
  | cutN hb hle1 hle2 hle _ _ ih1 ih2 => exact .cutN hb hle1 hle2 hle ih1 ih2
  | sub hle _ ih => exact .sub hle ih
  | omegaRule _ hip hdom hOm hΔ _ _ ih_maj ih_min =>
    exact .omegaRule hip hdom hOm hΔ ih_maj ih_min

/-! ## 6. Context Helpers and Compound Connective Inversions for `InfProof` -/

theorem subCtx_swap_head (P Q : InfForm) {Δ Γ : List InfForm}
    (hsub : SubCtx Δ (P :: Γ)) : SubCtx (Q :: Δ) (P :: Q :: Γ) := by
  intro X hX
  rcases List.mem_cons.mp hX with rfl | hx
  · exact List.mem_cons_of_mem _ List.mem_cons_self
  · rcases List.mem_cons.mp (hsub _ hx) with rfl | hxg
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hxg)

theorem subCtx_swap_head2 (P Q1 Q2 : InfForm) {Δ Γ : List InfForm}
    (hsub : SubCtx Δ (P :: Γ)) : SubCtx (Q1 :: Q2 :: Δ) (P :: Q1 :: Q2 :: Γ) := by
  intro X hX
  rcases List.mem_cons.mp hX with rfl | hx1
  · exact List.mem_cons_of_mem _ List.mem_cons_self
  · rcases List.mem_cons.mp hx1 with rfl | hx2
    · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
    · rcases List.mem_cons.mp (hsub _ hx2) with rfl | hxg
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hxg))

theorem subCtx_comm_head (A B : InfForm) (Γ : List InfForm) :
    SubCtx (A :: B :: Γ) (B :: A :: Γ) := by
  intro X hX
  rcases List.mem_cons.mp hX with rfl | hx
  · exact List.mem_cons_of_mem _ List.mem_cons_self
  · rcases List.mem_cons.mp hx with rfl | hxg
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hxg)

theorem subCtx_contract_head (A : InfForm) (Γ : List InfForm) :
    SubCtx (A :: A :: Γ) (A :: Γ) := by
  intro X hX
  rcases List.mem_cons.mp hX with rfl | hx
  · exact List.mem_cons_self
  · exact hx

theorem subCtx_rot3 (A A' B' : InfForm) (Γ : List InfForm) :
    SubCtx (A :: A' :: B' :: Γ) (A' :: B' :: A :: Γ) := by
  intro X hX
  rcases List.mem_cons.mp hX with rfl | hx1
  · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
  · rcases List.mem_cons.mp hx1 with rfl | hx2
    · exact List.mem_cons_self
    · rcases List.mem_cons.mp hx2 with rfl | hxg
      · exact List.mem_cons_of_mem _ List.mem_cons_self
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hxg))

theorem subCtx_rot21 (A B C : InfForm) (Γ : List InfForm) :
    SubCtx (A :: B :: C :: Γ) (C :: A :: B :: Γ) := by
  intro X hX
  rcases List.mem_cons.mp hX with rfl | hx1
  · exact List.mem_cons_of_mem _ List.mem_cons_self
  · rcases List.mem_cons.mp hx1 with rfl | hx2
    · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
    · rcases List.mem_cons.mp hx2 with rfl | hxg
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hxg))

theorem subCtx_rot22 (A B A' B' : InfForm) (Γ : List InfForm) :
    SubCtx (A :: B :: A' :: B' :: Γ) (A' :: B' :: A :: B :: Γ) := by
  intro X hX
  rcases List.mem_cons.mp hX with rfl | hx1
  · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
  · rcases List.mem_cons.mp hx1 with rfl | hx2
    · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
    · rcases List.mem_cons.mp hx2 with rfl | hx3
      · exact List.mem_cons_self
      · rcases List.mem_cons.mp hx3 with rfl | hxg
        · exact List.mem_cons_of_mem _ List.mem_cons_self
        · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hxg)))

private theorem subCtx_omega_maj (P : InfForm) (Ξ_front : List InfForm) {Δ Γ : List InfForm}
    (hsub : SubCtx Δ (P :: Γ)) : SubCtx (Ξ_front ++ Δ) (P :: (Ξ_front ++ Γ)) := by
  intro X hX
  rcases List.mem_append.mp hX with hl | hr
  · exact List.mem_cons_of_mem _ (List.mem_append_left _ hl)
  · rcases List.mem_cons.mp (hsub _ hr) with rfl | hg
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (List.mem_append_right _ hg)

private theorem subCtx_omega_min (P : InfForm) (Ξ_back : List InfForm) {Δ Γ : List InfForm}
    (hsub : SubCtx Δ (P :: Γ)) : SubCtx (Δ ++ Ξ_back) (P :: (Γ ++ Ξ_back)) := by
  intro X hX
  rcases List.mem_append.mp hX with hl | hr
  · rcases List.mem_cons.mp (hsub _ hl) with rfl | hg
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (List.mem_append_left _ hg)
  · exact List.mem_cons_of_mem _ (List.mem_append_right _ hr)

private theorem seqK_inv_le [HydraRule] {K : Nat} {P : InfForm} (hP : IsNonNegGuard P)
    {Δ Γ Γ' : List InfForm} (hsub : SubCtx Δ (P :: Γ)) (hΓ : SubCtx Γ Γ') :
    seqK K Δ ≤ seqK K Γ' := by
  calc seqK K Δ
    _ ≤ seqK K (P :: Γ) := seqK_mono (Nat.le_refl K) hsub
    _ = seqK K Γ := seqK_cons_nonNegGuard K hP Γ
    _ ≤ seqK K Γ' := seqK_mono (Nat.le_refl K) hΓ

private theorem leK_sub_oneOT [HydraRule] (rules : OrdRules) {k : Nat} {b a : OT}
    (h : LeK k (b ++ oneOT) a) : LeK k b a :=
  .lt (rules.ltK_of_ltK_of_leK (rules.ltK_append_nonempty b (by simp [oneOT])) h)

theorem lit_false_elim [HydraRule] (rules : OrdRules) {r : Nat} {a : OT} {K : Nat} {Δ Γ : List InfForm}
    (hd : InfProof r a K Δ) (hsub : SubCtx Δ (.lit false :: Γ)) : InfProof r a K Γ := by
  have hP : IsNonNegGuard (.lit false) := trivial
  induction hd generalizing Γ with
  | axLit ha hm =>
    rcases List.mem_cons.mp (hsub _ hm) with hbad | hmg
    · cases hbad
    · exact .axLit ha hmg
  | axAtom ha hp hn =>
    rcases List.mem_cons.mp (hsub _ hp) with hbad | hpg
    · cases hbad
    · rcases List.mem_cons.mp (hsub _ hn) with hbad | hng
      · cases hbad
      · exact .axAtom ha hpg hng
  | axN0 ha hm =>
    rcases List.mem_cons.mp (hsub _ hm) with hbad | hmg
    · cases hbad
    · exact .axN0 ha hmg
  | axN ha hp hn =>
    rcases List.mem_cons.mp (hsub _ hp) with hbad | hpg
    · cases hbad
    · rcases List.mem_cons.mp (hsub _ hn) with hbad | hng
      · cases hbad
      · exact .axN ha hpg hng
  | stepN hm hle _ ih =>
    rcases List.mem_cons.mp (hsub _ hm) with hbad | hmg
    · cases hbad
    · exact .stepN hmg
        (rules.leK_mono_k (seqK_inv_le hP hsub (SubCtx.refl Γ)) hle)
        (ih (subCtx_swap_head (.lit false) _ hsub))
  | stepP hm hle _ ih =>
    rcases List.mem_cons.mp (hsub _ hm) with hbad | hmg
    · cases hbad
    · exact .stepP hmg
        (rules.leK_mono_k (seqK_inv_le hP hsub (SubCtx.refl Γ)) hle)
        (ih (subCtx_swap_head (.lit false) _ hsub))
  | and hm hb hle1 hle2 hle _ _ ih1 ih2 =>
    rcases List.mem_cons.mp (hsub _ hm) with hbad | hmg
    · cases hbad
    · exact .and hmg hb
        (rules.leK_mono_k (seqK_inv_le hP (subCtx_swap_head (.lit false) _ hsub) (SubCtx.refl _)) hle1)
        (rules.leK_mono_k (seqK_inv_le hP (subCtx_swap_head (.lit false) _ hsub) (SubCtx.refl _)) hle2)
        (rules.leK_mono_k (seqK_inv_le hP hsub (SubCtx.refl Γ)) hle)
        (ih1 (subCtx_swap_head (.lit false) _ hsub))
        (ih2 (subCtx_swap_head (.lit false) _ hsub))
  | or hm hle _ ih =>
    rcases List.mem_cons.mp (hsub _ hm) with hbad | hmg
    · cases hbad
    · exact .or hmg
        (rules.leK_mono_k (seqK_inv_le hP hsub (SubCtx.refl Γ)) hle)
        (ih (subCtx_swap_head2 (.lit false) _ _ hsub))
  | all0 hm hle _ ih =>
    rcases List.mem_cons.mp (hsub _ hm) with hbad | hmg
    · cases hbad
    · exact .all0 hmg
        (fun n => rules.leK_mono_k
          (seqK_inv_le hP (subCtx_swap_head (.lit false) _ hsub) (SubCtx.refl _)) (hle n))
        (fun n => ih n (subCtx_swap_head (.lit false) _ hsub))
  | ex0 hm hle _ ih =>
    rcases List.mem_cons.mp (hsub _ hm) with hbad | hmg
    · cases hbad
    · exact .ex0 hmg
        (rules.leK_mono_k (seqK_inv_le hP hsub (SubCtx.refl Γ)) hle)
        (ih (subCtx_swap_head (.lit false) _ hsub))
  | all1 hm hle _ ih =>
    rcases List.mem_cons.mp (hsub _ hm) with hbad | hmg
    · cases hbad
    · exact .all1 hmg
        (fun S => rules.leK_mono_k
          (seqK_inv_le hP (subCtx_swap_head (.lit false) _ hsub) (SubCtx.refl _)) (hle S))
        (fun S => ih S (subCtx_swap_head (.lit false) _ hsub))
  | ex1 hm hle _ ih =>
    rcases List.mem_cons.mp (hsub _ hm) with hbad | hmg
    · cases hbad
    · exact .ex1 hmg
        (rules.leK_mono_k (seqK_inv_le hP hsub (SubCtx.refl Γ)) hle)
        (ih (subCtx_swap_head (.lit false) _ hsub))
  | cutN hb hle1 hle2 hle _ _ ih1 ih2 =>
    exact .cutN hb
      (rules.leK_mono_k (seqK_inv_le hP hsub (SubCtx.refl Γ)) hle1)
      (rules.leK_mono_k (seqK_inv_le hP (subCtx_swap_head (.lit false) _ hsub) (SubCtx.refl _)) hle2)
      (rules.leK_mono_k (seqK_inv_le hP hsub (SubCtx.refl Γ)) hle)
      (ih1 (subCtx_swap_head (.lit false) _ hsub))
      (ih2 (subCtx_swap_head (.lit false) _ hsub))
  | cut hr' hrl hb hle1 hle2 hle _ _ ih1 ih2 =>
    exact .cut hr' hrl hb
      (rules.leK_mono_k (seqK_inv_le hP (subCtx_swap_head (.lit false) _ hsub) (SubCtx.refl _)) hle1)
      (rules.leK_mono_k (seqK_inv_le hP (subCtx_swap_head (.lit false) _ hsub) (SubCtx.refl _)) hle2)
      (rules.leK_mono_k (seqK_inv_le hP hsub (SubCtx.refl Γ)) hle)
      (ih1 (subCtx_swap_head (.lit false) _ hsub))
      (ih2 (subCtx_swap_head (.lit false) _ hsub))
  | sub hle _ ih =>
    exact .sub (rules.leK_mono_k (seqK_inv_le hP hsub (SubCtx.refl Γ)) hle) (ih hsub)
  | omegaRule hip hdom hOm hΔ _ _ ih_maj ih_min =>
    exact .omegaRule hip hdom hOm hΔ
      (ih_maj (subCtx_omega_maj (.lit false) _ hsub))
      (fun z Ξ K' hK' hIn hOz hΞ hcf =>
        ih_min z Ξ K' hK' hIn hOz hΞ hcf (subCtx_omega_min (.lit false) Ξ hsub))

theorem inv_and_left [HydraRule] (rules : OrdRules) {r : Nat} {a : OT} {K : Nat} {A B : InfForm}
    {Δ Γ : List InfForm}
    (hd : InfProof r a K Δ) (hsub : SubCtx Δ (.and A B :: Γ)) :
    InfProof r a K (A :: Γ) := by
  have hP : IsNonNegGuard (.and A B) := trivial
  have hTail : ∀ Γ0 : List InfForm, SubCtx Γ0 (A :: Γ0) := fun _ _ h => List.mem_cons_of_mem A h
  induction hd generalizing Γ with
  | axLit ha hm =>
    rcases List.mem_cons.mp (hsub _ hm) with hbad | hmg
    · cases hbad
    · exact .axLit ha (List.mem_cons_of_mem _ hmg)
  | axAtom ha hp hn =>
    rcases List.mem_cons.mp (hsub _ hp) with hbad | hpg
    · cases hbad
    · rcases List.mem_cons.mp (hsub _ hn) with hbad | hng
      · cases hbad
      · exact .axAtom ha (List.mem_cons_of_mem _ hpg) (List.mem_cons_of_mem _ hng)
  | axN0 ha hm =>
    rcases List.mem_cons.mp (hsub _ hm) with hbad | hmg
    · cases hbad
    · exact .axN0 ha (List.mem_cons_of_mem _ hmg)
  | axN ha hp hn =>
    rcases List.mem_cons.mp (hsub _ hp) with hbad | hpg
    · cases hbad
    · rcases List.mem_cons.mp (hsub _ hn) with hbad | hng
      · cases hbad
      · exact .axN ha (List.mem_cons_of_mem _ hpg) (List.mem_cons_of_mem _ hng)
  | stepN hm hle _ ih =>
    rcases List.mem_cons.mp (hsub _ hm) with hbad | hmg
    · cases hbad
    · exact .stepN (List.mem_cons_of_mem _ hmg)
        (rules.leK_mono_k (seqK_inv_le hP hsub (hTail Γ)) hle)
        (weaken_ctx rules (ih (subCtx_swap_head (.and A B) _ hsub)) (subCtx_comm_head A _ Γ))
  | stepP hm hle _ ih =>
    rcases List.mem_cons.mp (hsub _ hm) with hbad | hmg
    · cases hbad
    · exact .stepP (List.mem_cons_of_mem _ hmg)
        (rules.leK_mono_k (seqK_inv_le hP hsub (hTail Γ)) hle)
        (weaken_ctx rules (ih (subCtx_swap_head (.and A B) _ hsub)) (subCtx_comm_head A _ Γ))
  | @and _ _ _ _ K0 A' B' _ hm hb hle1 hle2 hle _ _ ih1 ih2 =>
    rcases List.mem_cons.mp (hsub _ hm) with heq | hmg
    · injection heq with hA hB; subst hA; subst hB
      have h1 := weaken_ctx rules (ih1 (subCtx_swap_head (.and A' B') A' hsub))
        (subCtx_contract_head A' Γ)
      have hb_le_a : LeK (seqK K0 (A' :: Γ)) _ _ :=
        rules.leK_trans
          (rules.leK_mono_k (seqK_inv_le hP (subCtx_swap_head (.and A' B') A' hsub)
            (SubCtx.refl _)) hle1)
          (rules.leK_mono_k (seqK_inv_le hP hsub (hTail Γ)) (leK_sub_oneOT rules hle))
      exact .sub hb_le_a h1
    · exact .and (List.mem_cons_of_mem _ hmg) hb
        (rules.leK_mono_k (seqK_inv_le hP (subCtx_swap_head (.and A B) A' hsub)
          (SubCtx.trans (hTail _) (subCtx_comm_head A A' Γ))) hle1)
        (rules.leK_mono_k (seqK_inv_le hP (subCtx_swap_head (.and A B) B' hsub)
          (SubCtx.trans (hTail _) (subCtx_comm_head A B' Γ))) hle2)
        (rules.leK_mono_k (seqK_inv_le hP hsub (hTail Γ)) hle)
        (weaken_ctx rules (ih1 (subCtx_swap_head (.and A B) A' hsub)) (subCtx_comm_head A A' Γ))
        (weaken_ctx rules (ih2 (subCtx_swap_head (.and A B) B' hsub)) (subCtx_comm_head A B' Γ))
  | @or _ _ _ A' B' _ hm hle _ ih =>
    rcases List.mem_cons.mp (hsub _ hm) with hbad | hmg
    · cases hbad
    · exact .or (List.mem_cons_of_mem _ hmg)
        (rules.leK_mono_k (seqK_inv_le hP hsub (hTail Γ)) hle)
        (weaken_ctx rules (ih (subCtx_swap_head2 (.and A B) A' B' hsub)) (subCtx_rot3 A A' B' Γ))
  | @all0 _ _ _ f' _ hm hle _ ih =>
    rcases List.mem_cons.mp (hsub _ hm) with hbad | hmg
    · cases hbad
    · exact .all0 (List.mem_cons_of_mem _ hmg)
        (fun n => rules.leK_mono_k (seqK_inv_le hP (subCtx_swap_head (.and A B) (f' n) hsub)
          (SubCtx.trans (hTail _) (subCtx_comm_head A (f' n) Γ))) (hle n))
        (fun n => weaken_ctx rules (ih n (subCtx_swap_head (.and A B) (f' n) hsub))
          (subCtx_comm_head A (f' n) Γ))
  | @ex0 _ _ _ _ f' _ hm hle _ ih =>
    rcases List.mem_cons.mp (hsub _ hm) with hbad | hmg
    · cases hbad
    · exact .ex0 (List.mem_cons_of_mem _ hmg)
        (rules.leK_mono_k (seqK_inv_le hP hsub (hTail Γ)) hle)
        (weaken_ctx rules (ih (subCtx_swap_head (.and A B) (f' _) hsub))
          (subCtx_comm_head A (f' _) Γ))
  | @all1 _ _ _ F' _ hm hle _ ih =>
    rcases List.mem_cons.mp (hsub _ hm) with hbad | hmg
    · cases hbad
    · exact .all1 (List.mem_cons_of_mem _ hmg)
        (fun S => rules.leK_mono_k (seqK_inv_le hP (subCtx_swap_head (.and A B) (F' S) hsub)
          (SubCtx.trans (hTail _) (subCtx_comm_head A (F' S) Γ))) (hle S))
        (fun S => weaken_ctx rules (ih S (subCtx_swap_head (.and A B) (F' S) hsub))
          (subCtx_comm_head A (F' S) Γ))
  | @ex1 _ _ _ _ F' _ hm hle _ ih =>
    rcases List.mem_cons.mp (hsub _ hm) with hbad | hmg
    · cases hbad
    · exact .ex1 (List.mem_cons_of_mem _ hmg)
        (rules.leK_mono_k (seqK_inv_le hP hsub (hTail Γ)) hle)
        (weaken_ctx rules (ih (subCtx_swap_head (.and A B) (F' _) hsub))
          (subCtx_comm_head A (F' _) Γ))
  | cutN hb hle1 hle2 hle _ _ ih1 ih2 =>
    exact .cutN hb
      (rules.leK_mono_k (seqK_inv_le hP hsub (hTail Γ)) hle1)
      (rules.leK_mono_k (seqK_inv_le hP (subCtx_swap_head (.and A B) _ hsub)
        (SubCtx.trans (hTail _) (subCtx_comm_head A _ Γ))) hle2)
      (rules.leK_mono_k (seqK_inv_le hP hsub (hTail Γ)) hle)
      (weaken_ctx rules (ih1 (subCtx_swap_head (.and A B) _ hsub)) (subCtx_comm_head A _ Γ))
      (weaken_ctx rules (ih2 (subCtx_swap_head (.and A B) _ hsub)) (subCtx_comm_head A _ Γ))
  | @cut _ _ _ _ _ _ C _ hr' hrl hb hle1 hle2 hle _ _ ih1 ih2 =>
    exact .cut hr' hrl hb
      (rules.leK_mono_k (seqK_inv_le hP (subCtx_swap_head (.and A B) C hsub)
        (SubCtx.trans (hTail _) (subCtx_comm_head A C Γ))) hle1)
      (rules.leK_mono_k (seqK_inv_le hP (subCtx_swap_head (.and A B) C.neg hsub)
        (SubCtx.trans (hTail _) (subCtx_comm_head A C.neg Γ))) hle2)
      (rules.leK_mono_k (seqK_inv_le hP hsub (hTail Γ)) hle)
      (weaken_ctx rules (ih1 (subCtx_swap_head (.and A B) C hsub)) (subCtx_comm_head A C Γ))
      (weaken_ctx rules (ih2 (subCtx_swap_head (.and A B) C.neg hsub)) (subCtx_comm_head A C.neg Γ))
  | sub hle _ ih =>
    exact .sub (rules.leK_mono_k (seqK_inv_le hP hsub (hTail Γ)) hle) (ih hsub)
  | omegaRule hip hdom hOm hΔ _ _ ih_maj ih_min =>
    refine .omegaRule hip hdom hOm hΔ ?_ ?_
    · refine weaken_ctx rules (ih_maj (subCtx_omega_maj (.and A B) _ hsub)) ?_
      intro X hX
      rcases List.mem_cons.mp hX with rfl | hm
      · exact List.mem_append_right _ List.mem_cons_self
      · rcases List.mem_append.mp hm with hl | hr
        · exact List.mem_append_left _ hl
        · exact List.mem_append_right _ (List.mem_cons_of_mem _ hr)
    · intro z Ξ K' hK' hIn hOz hΞ hcf
      exact ih_min z Ξ K' hK' hIn hOz hΞ hcf (subCtx_omega_min (.and A B) Ξ hsub)

theorem inv_and_right [HydraRule] (rules : OrdRules) {r : Nat} {a : OT} {K : Nat} {A B : InfForm}
    {Δ Γ : List InfForm}
    (hd : InfProof r a K Δ) (hsub : SubCtx Δ (.and A B :: Γ)) :
    InfProof r a K (B :: Γ) := by
  have hP : IsNonNegGuard (.and A B) := trivial
  have hTail : ∀ Γ0 : List InfForm, SubCtx Γ0 (B :: Γ0) := fun _ _ h => List.mem_cons_of_mem B h
  induction hd generalizing Γ with
  | axLit ha hm =>
    rcases List.mem_cons.mp (hsub _ hm) with hbad | hmg
    · cases hbad
    · exact .axLit ha (List.mem_cons_of_mem _ hmg)
  | axAtom ha hp hn =>
    rcases List.mem_cons.mp (hsub _ hp) with hbad | hpg
    · cases hbad
    · rcases List.mem_cons.mp (hsub _ hn) with hbad | hng
      · cases hbad
      · exact .axAtom ha (List.mem_cons_of_mem _ hpg) (List.mem_cons_of_mem _ hng)
  | axN0 ha hm =>
    rcases List.mem_cons.mp (hsub _ hm) with hbad | hmg
    · cases hbad
    · exact .axN0 ha (List.mem_cons_of_mem _ hmg)
  | axN ha hp hn =>
    rcases List.mem_cons.mp (hsub _ hp) with hbad | hpg
    · cases hbad
    · rcases List.mem_cons.mp (hsub _ hn) with hbad | hng
      · cases hbad
      · exact .axN ha (List.mem_cons_of_mem _ hpg) (List.mem_cons_of_mem _ hng)
  | stepN hm hle _ ih =>
    rcases List.mem_cons.mp (hsub _ hm) with hbad | hmg
    · cases hbad
    · exact .stepN (List.mem_cons_of_mem _ hmg)
        (rules.leK_mono_k (seqK_inv_le hP hsub (hTail Γ)) hle)
        (weaken_ctx rules (ih (subCtx_swap_head (.and A B) _ hsub)) (subCtx_comm_head B _ Γ))
  | stepP hm hle _ ih =>
    rcases List.mem_cons.mp (hsub _ hm) with hbad | hmg
    · cases hbad
    · exact .stepP (List.mem_cons_of_mem _ hmg)
        (rules.leK_mono_k (seqK_inv_le hP hsub (hTail Γ)) hle)
        (weaken_ctx rules (ih (subCtx_swap_head (.and A B) _ hsub)) (subCtx_comm_head B _ Γ))
  | @and _ _ _ _ K0 A' B' _ hm hb hle1 hle2 hle _ _ ih1 ih2 =>
    rcases List.mem_cons.mp (hsub _ hm) with heq | hmg
    · injection heq with hA hB; subst hA; subst hB
      have h2 := weaken_ctx rules (ih2 (subCtx_swap_head (.and A' B') B' hsub))
        (subCtx_contract_head B' Γ)
      have hb_le_a : LeK (seqK K0 (B' :: Γ)) _ _ :=
        rules.leK_trans
          (rules.leK_mono_k (seqK_inv_le hP (subCtx_swap_head (.and A' B') B' hsub)
            (SubCtx.refl _)) hle2)
          (rules.leK_mono_k (seqK_inv_le hP hsub (hTail Γ)) (leK_sub_oneOT rules hle))
      exact .sub hb_le_a h2
    · exact .and (List.mem_cons_of_mem _ hmg) hb
        (rules.leK_mono_k (seqK_inv_le hP (subCtx_swap_head (.and A B) A' hsub)
          (SubCtx.trans (hTail _) (subCtx_comm_head B A' Γ))) hle1)
        (rules.leK_mono_k (seqK_inv_le hP (subCtx_swap_head (.and A B) B' hsub)
          (SubCtx.trans (hTail _) (subCtx_comm_head B B' Γ))) hle2)
        (rules.leK_mono_k (seqK_inv_le hP hsub (hTail Γ)) hle)
        (weaken_ctx rules (ih1 (subCtx_swap_head (.and A B) A' hsub)) (subCtx_comm_head B A' Γ))
        (weaken_ctx rules (ih2 (subCtx_swap_head (.and A B) B' hsub)) (subCtx_comm_head B B' Γ))
  | @or _ _ _ A' B' _ hm hle _ ih =>
    rcases List.mem_cons.mp (hsub _ hm) with hbad | hmg
    · cases hbad
    · exact .or (List.mem_cons_of_mem _ hmg)
        (rules.leK_mono_k (seqK_inv_le hP hsub (hTail Γ)) hle)
        (weaken_ctx rules (ih (subCtx_swap_head2 (.and A B) A' B' hsub)) (subCtx_rot3 B A' B' Γ))
  | @all0 _ _ _ f' _ hm hle _ ih =>
    rcases List.mem_cons.mp (hsub _ hm) with hbad | hmg
    · cases hbad
    · exact .all0 (List.mem_cons_of_mem _ hmg)
        (fun n => rules.leK_mono_k (seqK_inv_le hP (subCtx_swap_head (.and A B) (f' n) hsub)
          (SubCtx.trans (hTail _) (subCtx_comm_head B (f' n) Γ))) (hle n))
        (fun n => weaken_ctx rules (ih n (subCtx_swap_head (.and A B) (f' n) hsub))
          (subCtx_comm_head B (f' n) Γ))
  | @ex0 _ _ _ _ f' _ hm hle _ ih =>
    rcases List.mem_cons.mp (hsub _ hm) with hbad | hmg
    · cases hbad
    · exact .ex0 (List.mem_cons_of_mem _ hmg)
        (rules.leK_mono_k (seqK_inv_le hP hsub (hTail Γ)) hle)
        (weaken_ctx rules (ih (subCtx_swap_head (.and A B) (f' _) hsub))
          (subCtx_comm_head B (f' _) Γ))
  | @all1 _ _ _ F' _ hm hle _ ih =>
    rcases List.mem_cons.mp (hsub _ hm) with hbad | hmg
    · cases hbad
    · exact .all1 (List.mem_cons_of_mem _ hmg)
        (fun S => rules.leK_mono_k (seqK_inv_le hP (subCtx_swap_head (.and A B) (F' S) hsub)
          (SubCtx.trans (hTail _) (subCtx_comm_head B (F' S) Γ))) (hle S))
        (fun S => weaken_ctx rules (ih S (subCtx_swap_head (.and A B) (F' S) hsub))
          (subCtx_comm_head B (F' S) Γ))
  | @ex1 _ _ _ _ F' _ hm hle _ ih =>
    rcases List.mem_cons.mp (hsub _ hm) with hbad | hmg
    · cases hbad
    · exact .ex1 (List.mem_cons_of_mem _ hmg)
        (rules.leK_mono_k (seqK_inv_le hP hsub (hTail Γ)) hle)
        (weaken_ctx rules (ih (subCtx_swap_head (.and A B) (F' _) hsub))
          (subCtx_comm_head B (F' _) Γ))
  | cutN hb hle1 hle2 hle _ _ ih1 ih2 =>
    exact .cutN hb
      (rules.leK_mono_k (seqK_inv_le hP hsub (hTail Γ)) hle1)
      (rules.leK_mono_k (seqK_inv_le hP (subCtx_swap_head (.and A B) _ hsub)
        (SubCtx.trans (hTail _) (subCtx_comm_head B _ Γ))) hle2)
      (rules.leK_mono_k (seqK_inv_le hP hsub (hTail Γ)) hle)
      (weaken_ctx rules (ih1 (subCtx_swap_head (.and A B) _ hsub)) (subCtx_comm_head B _ Γ))
      (weaken_ctx rules (ih2 (subCtx_swap_head (.and A B) _ hsub)) (subCtx_comm_head B _ Γ))
  | @cut _ _ _ _ _ _ C _ hr' hrl hb hle1 hle2 hle _ _ ih1 ih2 =>
    exact .cut hr' hrl hb
      (rules.leK_mono_k (seqK_inv_le hP (subCtx_swap_head (.and A B) C hsub)
        (SubCtx.trans (hTail _) (subCtx_comm_head B C Γ))) hle1)
      (rules.leK_mono_k (seqK_inv_le hP (subCtx_swap_head (.and A B) C.neg hsub)
        (SubCtx.trans (hTail _) (subCtx_comm_head B C.neg Γ))) hle2)
      (rules.leK_mono_k (seqK_inv_le hP hsub (hTail Γ)) hle)
      (weaken_ctx rules (ih1 (subCtx_swap_head (.and A B) C hsub)) (subCtx_comm_head B C Γ))
      (weaken_ctx rules (ih2 (subCtx_swap_head (.and A B) C.neg hsub)) (subCtx_comm_head B C.neg Γ))
  | sub hle _ ih =>
    exact .sub (rules.leK_mono_k (seqK_inv_le hP hsub (hTail Γ)) hle) (ih hsub)
  | omegaRule hip hdom hOm hΔ _ _ ih_maj ih_min =>
    refine .omegaRule hip hdom hOm hΔ ?_ ?_
    · refine weaken_ctx rules (ih_maj (subCtx_omega_maj (.and A B) _ hsub)) ?_
      intro X hX
      rcases List.mem_cons.mp hX with rfl | hm
      · exact List.mem_append_right _ List.mem_cons_self
      · rcases List.mem_append.mp hm with hl | hr
        · exact List.mem_append_left _ hl
        · exact List.mem_append_right _ (List.mem_cons_of_mem _ hr)
    · intro z Ξ K' hK' hIn hOz hΞ hcf
      exact ih_min z Ξ K' hK' hIn hOz hΞ hcf (subCtx_omega_min (.and A B) Ξ hsub)

theorem inv_or [HydraRule] (rules : OrdRules) {r : Nat} {a : OT} {K : Nat} {A B : InfForm}
    {Δ Γ : List InfForm}
    (hd : InfProof r a K Δ) (hsub : SubCtx Δ (.or A B :: Γ)) :
    InfProof r a K (A :: B :: Γ) := by
  have hP : IsNonNegGuard (.or A B) := trivial
  have hTail : ∀ Γ0 : List InfForm, SubCtx Γ0 (A :: B :: Γ0) :=
    fun _ _ h => List.mem_cons_of_mem A (List.mem_cons_of_mem B h)
  induction hd generalizing Γ with
  | axLit ha hm =>
    rcases List.mem_cons.mp (hsub _ hm) with hbad | hmg
    · cases hbad
    · exact .axLit ha (hTail Γ _ hmg)
  | axAtom ha hp hn =>
    rcases List.mem_cons.mp (hsub _ hp) with hbad | hpg
    · cases hbad
    · rcases List.mem_cons.mp (hsub _ hn) with hbad | hng
      · cases hbad
      · exact .axAtom ha (hTail Γ _ hpg) (hTail Γ _ hng)
  | axN0 ha hm =>
    rcases List.mem_cons.mp (hsub _ hm) with hbad | hmg
    · cases hbad
    · exact .axN0 ha (hTail Γ _ hmg)
  | axN ha hp hn =>
    rcases List.mem_cons.mp (hsub _ hp) with hbad | hpg
    · cases hbad
    · rcases List.mem_cons.mp (hsub _ hn) with hbad | hng
      · cases hbad
      · exact .axN ha (hTail Γ _ hpg) (hTail Γ _ hng)
  | stepN hm hle _ ih =>
    rcases List.mem_cons.mp (hsub _ hm) with hbad | hmg
    · cases hbad
    · exact .stepN (hTail Γ _ hmg)
        (rules.leK_mono_k (seqK_inv_le hP hsub (hTail Γ)) hle)
        (weaken_ctx rules (ih (subCtx_swap_head (.or A B) _ hsub)) (subCtx_rot21 A B _ Γ))
  | stepP hm hle _ ih =>
    rcases List.mem_cons.mp (hsub _ hm) with hbad | hmg
    · cases hbad
    · exact .stepP (hTail Γ _ hmg)
        (rules.leK_mono_k (seqK_inv_le hP hsub (hTail Γ)) hle)
        (weaken_ctx rules (ih (subCtx_swap_head (.or A B) _ hsub)) (subCtx_rot21 A B _ Γ))
  | @and _ _ _ _ _ A' B' _ hm hb hle1 hle2 hle _ _ ih1 ih2 =>
    rcases List.mem_cons.mp (hsub _ hm) with hbad | hmg
    · cases hbad
    · exact .and (hTail Γ _ hmg) hb
        (rules.leK_mono_k (seqK_inv_le hP (subCtx_swap_head (.or A B) A' hsub)
          (SubCtx.trans (hTail _) (subCtx_rot21 A B A' Γ))) hle1)
        (rules.leK_mono_k (seqK_inv_le hP (subCtx_swap_head (.or A B) B' hsub)
          (SubCtx.trans (hTail _) (subCtx_rot21 A B B' Γ))) hle2)
        (rules.leK_mono_k (seqK_inv_le hP hsub (hTail Γ)) hle)
        (weaken_ctx rules (ih1 (subCtx_swap_head (.or A B) A' hsub)) (subCtx_rot21 A B A' Γ))
        (weaken_ctx rules (ih2 (subCtx_swap_head (.or A B) B' hsub)) (subCtx_rot21 A B B' Γ))
  | @or _ b0 K0 A' B' _ hm hle _ ih =>
    rcases List.mem_cons.mp (hsub _ hm) with heq | hmg
    · injection heq with hA hB; subst hA; subst hB
      have h1 : InfProof r b0 K0 (A' :: B' :: Γ) := by
        refine weaken_ctx rules (ih (subCtx_swap_head2 (.or A' B') A' B' hsub)) ?_
        intro X hX
        rcases List.mem_cons.mp hX with rfl | hx1
        · exact List.mem_cons_self
        · rcases List.mem_cons.mp hx1 with rfl | hx2
          · exact List.mem_cons_of_mem _ List.mem_cons_self
          · exact hx2
      exact .sub (rules.leK_mono_k (seqK_inv_le hP hsub (hTail Γ)) (leK_sub_oneOT rules hle)) h1
    · exact .or (hTail Γ _ hmg)
        (rules.leK_mono_k (seqK_inv_le hP hsub (hTail Γ)) hle)
        (weaken_ctx rules (ih (subCtx_swap_head2 (.or A B) A' B' hsub)) (subCtx_rot22 A B A' B' Γ))
  | @all0 _ _ _ f' _ hm hle _ ih =>
    rcases List.mem_cons.mp (hsub _ hm) with hbad | hmg
    · cases hbad
    · exact .all0 (hTail Γ _ hmg)
        (fun n => rules.leK_mono_k (seqK_inv_le hP (subCtx_swap_head (.or A B) (f' n) hsub)
          (SubCtx.trans (hTail _) (subCtx_rot21 A B (f' n) Γ))) (hle n))
        (fun n => weaken_ctx rules (ih n (subCtx_swap_head (.or A B) (f' n) hsub))
          (subCtx_rot21 A B (f' n) Γ))
  | @ex0 _ _ _ _ f' _ hm hle _ ih =>
    rcases List.mem_cons.mp (hsub _ hm) with hbad | hmg
    · cases hbad
    · exact .ex0 (hTail Γ _ hmg)
        (rules.leK_mono_k (seqK_inv_le hP hsub (hTail Γ)) hle)
        (weaken_ctx rules (ih (subCtx_swap_head (.or A B) (f' _) hsub))
          (subCtx_rot21 A B (f' _) Γ))
  | @all1 _ _ _ F' _ hm hle _ ih =>
    rcases List.mem_cons.mp (hsub _ hm) with hbad | hmg
    · cases hbad
    · exact .all1 (hTail Γ _ hmg)
        (fun S => rules.leK_mono_k (seqK_inv_le hP (subCtx_swap_head (.or A B) (F' S) hsub)
          (SubCtx.trans (hTail _) (subCtx_rot21 A B (F' S) Γ))) (hle S))
        (fun S => weaken_ctx rules (ih S (subCtx_swap_head (.or A B) (F' S) hsub))
          (subCtx_rot21 A B (F' S) Γ))
  | @ex1 _ _ _ _ F' _ hm hle _ ih =>
    rcases List.mem_cons.mp (hsub _ hm) with hbad | hmg
    · cases hbad
    · exact .ex1 (hTail Γ _ hmg)
        (rules.leK_mono_k (seqK_inv_le hP hsub (hTail Γ)) hle)
        (weaken_ctx rules (ih (subCtx_swap_head (.or A B) (F' _) hsub))
          (subCtx_rot21 A B (F' _) Γ))
  | cutN hb hle1 hle2 hle _ _ ih1 ih2 =>
    exact .cutN hb
      (rules.leK_mono_k (seqK_inv_le hP hsub (hTail Γ)) hle1)
      (rules.leK_mono_k (seqK_inv_le hP (subCtx_swap_head (.or A B) _ hsub)
        (SubCtx.trans (hTail _) (subCtx_rot21 A B _ Γ))) hle2)
      (rules.leK_mono_k (seqK_inv_le hP hsub (hTail Γ)) hle)
      (weaken_ctx rules (ih1 (subCtx_swap_head (.or A B) _ hsub)) (subCtx_rot21 A B _ Γ))
      (weaken_ctx rules (ih2 (subCtx_swap_head (.or A B) _ hsub)) (subCtx_rot21 A B _ Γ))
  | @cut _ _ _ _ _ _ C _ hr' hrl hb hle1 hle2 hle _ _ ih1 ih2 =>
    exact .cut hr' hrl hb
      (rules.leK_mono_k (seqK_inv_le hP (subCtx_swap_head (.or A B) C hsub)
        (SubCtx.trans (hTail _) (subCtx_rot21 A B C Γ))) hle1)
      (rules.leK_mono_k (seqK_inv_le hP (subCtx_swap_head (.or A B) C.neg hsub)
        (SubCtx.trans (hTail _) (subCtx_rot21 A B C.neg Γ))) hle2)
      (rules.leK_mono_k (seqK_inv_le hP hsub (hTail Γ)) hle)
      (weaken_ctx rules (ih1 (subCtx_swap_head (.or A B) C hsub)) (subCtx_rot21 A B C Γ))
      (weaken_ctx rules (ih2 (subCtx_swap_head (.or A B) C.neg hsub)) (subCtx_rot21 A B C.neg Γ))
  | sub hle _ ih =>
    exact .sub (rules.leK_mono_k (seqK_inv_le hP hsub (hTail Γ)) hle) (ih hsub)
  | omegaRule hip hdom hOm hΔ _ _ ih_maj ih_min =>
    refine .omegaRule hip hdom hOm hΔ ?_ ?_
    · refine weaken_ctx rules (ih_maj (subCtx_omega_maj (.or A B) _ hsub)) ?_
      intro X hX
      rcases List.mem_cons.mp hX with rfl | hx1
      · exact List.mem_append_right _ List.mem_cons_self
      · rcases List.mem_cons.mp hx1 with rfl | hm
        · exact List.mem_append_right _ (List.mem_cons_of_mem _ List.mem_cons_self)
        · rcases List.mem_append.mp hm with hl | hr
          · exact List.mem_append_left _ hl
          · exact List.mem_append_right _ (hTail Γ _ hr)
    · intro z Ξ K' hK' hIn hOz hΞ hcf
      exact ih_min z Ξ K' hK' hIn hOz hΞ hcf (subCtx_omega_min (.or A B) Ξ hsub)

theorem inv_all0 [HydraRule] (rules : OrdRules) {r : Nat} {a : OT} {K : Nat} {f : Nat → InfForm}
    {Δ Γ : List InfForm}
    (hd : InfProof r a K Δ) (hsub : SubCtx Δ (.all0 f :: Γ)) (m : Nat) :
    InfProof r a K (f m :: Γ) := by
  have hP : IsNonNegGuard (.all0 f) := trivial
  have hTail : ∀ Γ0 : List InfForm, SubCtx Γ0 (f m :: Γ0) :=
    fun _ _ h => List.mem_cons_of_mem (f m) h
  induction hd generalizing Γ with
  | axLit ha hm =>
    rcases List.mem_cons.mp (hsub _ hm) with hbad | hmg
    · cases hbad
    · exact .axLit ha (List.mem_cons_of_mem _ hmg)
  | axAtom ha hp hn =>
    rcases List.mem_cons.mp (hsub _ hp) with hbad | hpg
    · cases hbad
    · rcases List.mem_cons.mp (hsub _ hn) with hbad | hng
      · cases hbad
      · exact .axAtom ha (List.mem_cons_of_mem _ hpg) (List.mem_cons_of_mem _ hng)
  | axN0 ha hm =>
    rcases List.mem_cons.mp (hsub _ hm) with hbad | hmg
    · cases hbad
    · exact .axN0 ha (List.mem_cons_of_mem _ hmg)
  | axN ha hp hn =>
    rcases List.mem_cons.mp (hsub _ hp) with hbad | hpg
    · cases hbad
    · rcases List.mem_cons.mp (hsub _ hn) with hbad | hng
      · cases hbad
      · exact .axN ha (List.mem_cons_of_mem _ hpg) (List.mem_cons_of_mem _ hng)
  | stepN hm hle _ ih =>
    rcases List.mem_cons.mp (hsub _ hm) with hbad | hmg
    · cases hbad
    · exact .stepN (List.mem_cons_of_mem _ hmg)
        (rules.leK_mono_k (seqK_inv_le hP hsub (hTail Γ)) hle)
        (weaken_ctx rules (ih (subCtx_swap_head (.all0 f) _ hsub)) (subCtx_comm_head (f m) _ Γ))
  | stepP hm hle _ ih =>
    rcases List.mem_cons.mp (hsub _ hm) with hbad | hmg
    · cases hbad
    · exact .stepP (List.mem_cons_of_mem _ hmg)
        (rules.leK_mono_k (seqK_inv_le hP hsub (hTail Γ)) hle)
        (weaken_ctx rules (ih (subCtx_swap_head (.all0 f) _ hsub)) (subCtx_comm_head (f m) _ Γ))
  | @and _ _ _ _ _ A' B' _ hm hb hle1 hle2 hle _ _ ih1 ih2 =>
    rcases List.mem_cons.mp (hsub _ hm) with hbad | hmg
    · cases hbad
    · exact .and (List.mem_cons_of_mem _ hmg) hb
        (rules.leK_mono_k (seqK_inv_le hP (subCtx_swap_head (.all0 f) A' hsub)
          (SubCtx.trans (hTail _) (subCtx_comm_head (f m) A' Γ))) hle1)
        (rules.leK_mono_k (seqK_inv_le hP (subCtx_swap_head (.all0 f) B' hsub)
          (SubCtx.trans (hTail _) (subCtx_comm_head (f m) B' Γ))) hle2)
        (rules.leK_mono_k (seqK_inv_le hP hsub (hTail Γ)) hle)
        (weaken_ctx rules (ih1 (subCtx_swap_head (.all0 f) A' hsub)) (subCtx_comm_head (f m) A' Γ))
        (weaken_ctx rules (ih2 (subCtx_swap_head (.all0 f) B' hsub)) (subCtx_comm_head (f m) B' Γ))
  | @or _ _ _ A' B' _ hm hle _ ih =>
    rcases List.mem_cons.mp (hsub _ hm) with hbad | hmg
    · cases hbad
    · exact .or (List.mem_cons_of_mem _ hmg)
        (rules.leK_mono_k (seqK_inv_le hP hsub (hTail Γ)) hle)
        (weaken_ctx rules (ih (subCtx_swap_head2 (.all0 f) A' B' hsub)) (subCtx_rot3 (f m) A' B' Γ))
  | @all0 _ _ _ f' _ hm hle _ ih =>
    rcases List.mem_cons.mp (hsub _ hm) with heq | hmg
    · injection heq with hf; subst hf
      have h1 := weaken_ctx rules (ih m (subCtx_swap_head (.all0 f') (f' m) hsub))
        (subCtx_contract_head (f' m) Γ)
      exact .sub (rules.leK_mono_k
        (seqK_inv_le hP (subCtx_swap_head (.all0 f') (f' m) hsub) (SubCtx.refl _))
        (leK_sub_oneOT rules (hle m))) h1
    · exact .all0 (List.mem_cons_of_mem _ hmg)
        (fun n => rules.leK_mono_k (seqK_inv_le hP (subCtx_swap_head (.all0 f) (f' n) hsub)
          (SubCtx.trans (hTail _) (subCtx_comm_head (f m) (f' n) Γ))) (hle n))
        (fun n => weaken_ctx rules (ih n (subCtx_swap_head (.all0 f) (f' n) hsub))
          (subCtx_comm_head (f m) (f' n) Γ))
  | @ex0 _ _ _ _ f' _ hm hle _ ih =>
    rcases List.mem_cons.mp (hsub _ hm) with hbad | hmg
    · cases hbad
    · exact .ex0 (List.mem_cons_of_mem _ hmg)
        (rules.leK_mono_k (seqK_inv_le hP hsub (hTail Γ)) hle)
        (weaken_ctx rules (ih (subCtx_swap_head (.all0 f) (f' _) hsub))
          (subCtx_comm_head (f m) (f' _) Γ))
  | @all1 _ _ _ F' _ hm hle _ ih =>
    rcases List.mem_cons.mp (hsub _ hm) with hbad | hmg
    · cases hbad
    · exact .all1 (List.mem_cons_of_mem _ hmg)
        (fun S => rules.leK_mono_k (seqK_inv_le hP (subCtx_swap_head (.all0 f) (F' S) hsub)
          (SubCtx.trans (hTail _) (subCtx_comm_head (f m) (F' S) Γ))) (hle S))
        (fun S => weaken_ctx rules (ih S (subCtx_swap_head (.all0 f) (F' S) hsub))
          (subCtx_comm_head (f m) (F' S) Γ))
  | @ex1 _ _ _ _ F' _ hm hle _ ih =>
    rcases List.mem_cons.mp (hsub _ hm) with hbad | hmg
    · cases hbad
    · exact .ex1 (List.mem_cons_of_mem _ hmg)
        (rules.leK_mono_k (seqK_inv_le hP hsub (hTail Γ)) hle)
        (weaken_ctx rules (ih (subCtx_swap_head (.all0 f) (F' _) hsub))
          (subCtx_comm_head (f m) (F' _) Γ))
  | cutN hb hle1 hle2 hle _ _ ih1 ih2 =>
    exact .cutN hb
      (rules.leK_mono_k (seqK_inv_le hP hsub (hTail Γ)) hle1)
      (rules.leK_mono_k (seqK_inv_le hP (subCtx_swap_head (.all0 f) _ hsub)
        (SubCtx.trans (hTail _) (subCtx_comm_head (f m) _ Γ))) hle2)
      (rules.leK_mono_k (seqK_inv_le hP hsub (hTail Γ)) hle)
      (weaken_ctx rules (ih1 (subCtx_swap_head (.all0 f) _ hsub)) (subCtx_comm_head (f m) _ Γ))
      (weaken_ctx rules (ih2 (subCtx_swap_head (.all0 f) _ hsub)) (subCtx_comm_head (f m) _ Γ))
  | @cut _ _ _ _ _ _ C _ hr' hrl hb hle1 hle2 hle _ _ ih1 ih2 =>
    exact .cut hr' hrl hb
      (rules.leK_mono_k (seqK_inv_le hP (subCtx_swap_head (.all0 f) C hsub)
        (SubCtx.trans (hTail _) (subCtx_comm_head (f m) C Γ))) hle1)
      (rules.leK_mono_k (seqK_inv_le hP (subCtx_swap_head (.all0 f) C.neg hsub)
        (SubCtx.trans (hTail _) (subCtx_comm_head (f m) C.neg Γ))) hle2)
      (rules.leK_mono_k (seqK_inv_le hP hsub (hTail Γ)) hle)
      (weaken_ctx rules (ih1 (subCtx_swap_head (.all0 f) C hsub)) (subCtx_comm_head (f m) C Γ))
      (weaken_ctx rules (ih2 (subCtx_swap_head (.all0 f) C.neg hsub)) (subCtx_comm_head (f m) C.neg Γ))
  | sub hle _ ih =>
    exact .sub (rules.leK_mono_k (seqK_inv_le hP hsub (hTail Γ)) hle) (ih hsub)
  | omegaRule hip hdom hOm hΔ _ _ ih_maj ih_min =>
    refine .omegaRule hip hdom hOm hΔ ?_ ?_
    · refine weaken_ctx rules (ih_maj (subCtx_omega_maj (.all0 f) _ hsub)) ?_
      intro X hX
      rcases List.mem_cons.mp hX with rfl | hm
      · exact List.mem_append_right _ List.mem_cons_self
      · rcases List.mem_append.mp hm with hl | hr
        · exact List.mem_append_left _ hl
        · exact List.mem_append_right _ (List.mem_cons_of_mem _ hr)
    · intro z Ξ K' hK' hIn hOz hΞ hcf
      exact ih_min z Ξ K' hK' hIn hOz hΞ hcf (subCtx_omega_min (.all0 f) Ξ hsub)

theorem inv_all1 [HydraRule] (rules : OrdRules) {r : Nat} {a : OT} {K : Nat} {F : SetCode → InfForm}
    {Δ Γ : List InfForm}
    (hd : InfProof r a K Δ) (hsub : SubCtx Δ (.all1 F :: Γ)) (S : SetCode) :
    InfProof r a K (F S :: Γ) := by
  have hP : IsNonNegGuard (.all1 F) := trivial
  have hTail : ∀ Γ0 : List InfForm, SubCtx Γ0 (F S :: Γ0) :=
    fun _ _ h => List.mem_cons_of_mem (F S) h
  induction hd generalizing Γ with
  | axLit ha hm =>
    rcases List.mem_cons.mp (hsub _ hm) with hbad | hmg
    · cases hbad
    · exact .axLit ha (List.mem_cons_of_mem _ hmg)
  | axAtom ha hp hn =>
    rcases List.mem_cons.mp (hsub _ hp) with hbad | hpg
    · cases hbad
    · rcases List.mem_cons.mp (hsub _ hn) with hbad | hng
      · cases hbad
      · exact .axAtom ha (List.mem_cons_of_mem _ hpg) (List.mem_cons_of_mem _ hng)
  | axN0 ha hm =>
    rcases List.mem_cons.mp (hsub _ hm) with hbad | hmg
    · cases hbad
    · exact .axN0 ha (List.mem_cons_of_mem _ hmg)
  | axN ha hp hn =>
    rcases List.mem_cons.mp (hsub _ hp) with hbad | hpg
    · cases hbad
    · rcases List.mem_cons.mp (hsub _ hn) with hbad | hng
      · cases hbad
      · exact .axN ha (List.mem_cons_of_mem _ hpg) (List.mem_cons_of_mem _ hng)
  | stepN hm hle _ ih =>
    rcases List.mem_cons.mp (hsub _ hm) with hbad | hmg
    · cases hbad
    · exact .stepN (List.mem_cons_of_mem _ hmg)
        (rules.leK_mono_k (seqK_inv_le hP hsub (hTail Γ)) hle)
        (weaken_ctx rules (ih (subCtx_swap_head (.all1 F) _ hsub)) (subCtx_comm_head (F S) _ Γ))
  | stepP hm hle _ ih =>
    rcases List.mem_cons.mp (hsub _ hm) with hbad | hmg
    · cases hbad
    · exact .stepP (List.mem_cons_of_mem _ hmg)
        (rules.leK_mono_k (seqK_inv_le hP hsub (hTail Γ)) hle)
        (weaken_ctx rules (ih (subCtx_swap_head (.all1 F) _ hsub)) (subCtx_comm_head (F S) _ Γ))
  | @and _ _ _ _ _ A' B' _ hm hb hle1 hle2 hle _ _ ih1 ih2 =>
    rcases List.mem_cons.mp (hsub _ hm) with hbad | hmg
    · cases hbad
    · exact .and (List.mem_cons_of_mem _ hmg) hb
        (rules.leK_mono_k (seqK_inv_le hP (subCtx_swap_head (.all1 F) A' hsub)
          (SubCtx.trans (hTail _) (subCtx_comm_head (F S) A' Γ))) hle1)
        (rules.leK_mono_k (seqK_inv_le hP (subCtx_swap_head (.all1 F) B' hsub)
          (SubCtx.trans (hTail _) (subCtx_comm_head (F S) B' Γ))) hle2)
        (rules.leK_mono_k (seqK_inv_le hP hsub (hTail Γ)) hle)
        (weaken_ctx rules (ih1 (subCtx_swap_head (.all1 F) A' hsub)) (subCtx_comm_head (F S) A' Γ))
        (weaken_ctx rules (ih2 (subCtx_swap_head (.all1 F) B' hsub)) (subCtx_comm_head (F S) B' Γ))
  | @or _ _ _ A' B' _ hm hle _ ih =>
    rcases List.mem_cons.mp (hsub _ hm) with hbad | hmg
    · cases hbad
    · exact .or (List.mem_cons_of_mem _ hmg)
        (rules.leK_mono_k (seqK_inv_le hP hsub (hTail Γ)) hle)
        (weaken_ctx rules (ih (subCtx_swap_head2 (.all1 F) A' B' hsub)) (subCtx_rot3 (F S) A' B' Γ))
  | @all0 _ _ _ f' _ hm hle _ ih =>
    rcases List.mem_cons.mp (hsub _ hm) with hbad | hmg
    · cases hbad
    · exact .all0 (List.mem_cons_of_mem _ hmg)
        (fun n => rules.leK_mono_k (seqK_inv_le hP (subCtx_swap_head (.all1 F) (f' n) hsub)
          (SubCtx.trans (hTail _) (subCtx_comm_head (F S) (f' n) Γ))) (hle n))
        (fun n => weaken_ctx rules (ih n (subCtx_swap_head (.all1 F) (f' n) hsub))
          (subCtx_comm_head (F S) (f' n) Γ))
  | @ex0 _ _ _ _ f' _ hm hle _ ih =>
    rcases List.mem_cons.mp (hsub _ hm) with hbad | hmg
    · cases hbad
    · exact .ex0 (List.mem_cons_of_mem _ hmg)
        (rules.leK_mono_k (seqK_inv_le hP hsub (hTail Γ)) hle)
        (weaken_ctx rules (ih (subCtx_swap_head (.all1 F) (f' _) hsub))
          (subCtx_comm_head (F S) (f' _) Γ))
  | @all1 _ _ _ F' _ hm hle _ ih =>
    rcases List.mem_cons.mp (hsub _ hm) with heq | hmg
    · injection heq with hF; subst hF
      have h1 := weaken_ctx rules (ih S (subCtx_swap_head (.all1 F') (F' S) hsub))
        (subCtx_contract_head (F' S) Γ)
      exact .sub (rules.leK_mono_k
        (seqK_inv_le hP (subCtx_swap_head (.all1 F') (F' S) hsub) (SubCtx.refl _))
        (leK_sub_oneOT rules (hle S))) h1
    · exact .all1 (List.mem_cons_of_mem _ hmg)
        (fun S' => rules.leK_mono_k (seqK_inv_le hP (subCtx_swap_head (.all1 F) (F' S') hsub)
          (SubCtx.trans (hTail _) (subCtx_comm_head (F S) (F' S') Γ))) (hle S'))
        (fun S' => weaken_ctx rules (ih S' (subCtx_swap_head (.all1 F) (F' S') hsub))
          (subCtx_comm_head (F S) (F' S') Γ))
  | @ex1 _ _ _ _ F' _ hm hle _ ih =>
    rcases List.mem_cons.mp (hsub _ hm) with hbad | hmg
    · cases hbad
    · exact .ex1 (List.mem_cons_of_mem _ hmg)
        (rules.leK_mono_k (seqK_inv_le hP hsub (hTail Γ)) hle)
        (weaken_ctx rules (ih (subCtx_swap_head (.all1 F) (F' _) hsub))
          (subCtx_comm_head (F S) (F' _) Γ))
  | cutN hb hle1 hle2 hle _ _ ih1 ih2 =>
    exact .cutN hb
      (rules.leK_mono_k (seqK_inv_le hP hsub (hTail Γ)) hle1)
      (rules.leK_mono_k (seqK_inv_le hP (subCtx_swap_head (.all1 F) _ hsub)
        (SubCtx.trans (hTail _) (subCtx_comm_head (F S) _ Γ))) hle2)
      (rules.leK_mono_k (seqK_inv_le hP hsub (hTail Γ)) hle)
      (weaken_ctx rules (ih1 (subCtx_swap_head (.all1 F) _ hsub)) (subCtx_comm_head (F S) _ Γ))
      (weaken_ctx rules (ih2 (subCtx_swap_head (.all1 F) _ hsub)) (subCtx_comm_head (F S) _ Γ))
  | @cut _ _ _ _ _ _ C _ hr' hrl hb hle1 hle2 hle _ _ ih1 ih2 =>
    exact .cut hr' hrl hb
      (rules.leK_mono_k (seqK_inv_le hP (subCtx_swap_head (.all1 F) C hsub)
        (SubCtx.trans (hTail _) (subCtx_comm_head (F S) C Γ))) hle1)
      (rules.leK_mono_k (seqK_inv_le hP (subCtx_swap_head (.all1 F) C.neg hsub)
        (SubCtx.trans (hTail _) (subCtx_comm_head (F S) C.neg Γ))) hle2)
      (rules.leK_mono_k (seqK_inv_le hP hsub (hTail Γ)) hle)
      (weaken_ctx rules (ih1 (subCtx_swap_head (.all1 F) C hsub)) (subCtx_comm_head (F S) C Γ))
      (weaken_ctx rules (ih2 (subCtx_swap_head (.all1 F) C.neg hsub)) (subCtx_comm_head (F S) C.neg Γ))
  | sub hle _ ih =>
    exact .sub (rules.leK_mono_k (seqK_inv_le hP hsub (hTail Γ)) hle) (ih hsub)
  | omegaRule hip hdom hOm hΔ _ _ ih_maj ih_min =>
    refine .omegaRule hip hdom hOm hΔ ?_ ?_
    · refine weaken_ctx rules (ih_maj (subCtx_omega_maj (.all1 F) _ hsub)) ?_
      intro X hX
      rcases List.mem_cons.mp hX with rfl | hm
      · exact List.mem_append_right _ List.mem_cons_self
      · rcases List.mem_append.mp hm with hl | hr
        · exact List.mem_append_left _ hl
        · exact List.mem_append_right _ (List.mem_cons_of_mem _ hr)
    · intro z Ξ K' hK' hIn hOz hΞ hcf
      exact ih_min z Ξ K' hK' hIn hOz hΞ hcf (subCtx_omega_min (.all1 F) Ξ hsub)

/-! ## 7. Uniform-Height Cut-Free Identity (`tautology`) -/

theorem tautology [HydraRule] (rules : OrdRules) {r0 : Nat} {A : InfForm} (hr : RankLe r0 A) :
    ∀ {r K : Nat} {Γ : List InfForm},
    1 ≤ K → A.neg ∈ Γ → A ∈ Γ →
    InfProof r (towerOmega (2 * r0 + 1)) K Γ := by
  induction hr with
  | lit rk b =>
    intro r K Γ _ hneg hpos
    have ha := hasOmega_towerOmega (d := 2 * rk + 1) (by omega)
    cases b with
    | true => exact .axLit ha hpos
    | false => exact .axLit ha hneg
  | guardN rk pos j =>
    intro r K Γ _ hneg hpos
    have ha := hasOmega_towerOmega (d := 2 * rk + 1) (by omega)
    cases pos with
    | true => exact .axN ha hpos hneg
    | false => exact .axN ha hneg hpos
  | atomP rk pos S e =>
    intro r K Γ _ hneg hpos
    have ha := hasOmega_towerOmega (d := 2 * rk + 1) (by omega)
    cases pos with
    | true => exact .axAtom ha hpos hneg
    | false => exact .axAtom ha hneg hpos
  | @and rk B C _ _ ihB ihC =>
    intro r K Γ hK hneg hpos
    have hk_ge : ∀ Δ, 1 ≤ seqK K Δ := fun Δ => Nat.le_trans hK (le_seqK_left K Δ)
    have hstep2 : LtK (seqK K Γ) (towerOmega (2 * rk + 2) ++ oneOT) (towerOmega (2 * (rk + 1) + 1)) := by
      have heq : 2 * (rk + 1) + 1 = (2 * rk + 2) + 1 := by omega
      rw [heq]; exact towerOmega_add_one_lt rules (hk_ge Γ)
    refine .or hneg (.lt hstep2) ?_
    have hstep1 : LtK (seqK K (B.neg :: C.neg :: Γ))
        (towerOmega (2 * rk + 1) ++ oneOT) (towerOmega (2 * rk + 2)) :=
      towerOmega_add_one_lt rules (hk_ge _)
    refine .and (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hpos))
      (hasOmega_towerOmega (by omega))
      (.refl _) (.refl _) (.lt hstep1) ?_ ?_
    · exact ihB hK (List.mem_cons_of_mem _ List.mem_cons_self) List.mem_cons_self
    · exact ihC hK (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
        List.mem_cons_self
  | @or rk B C _ _ ihB ihC =>
    intro r K Γ hK hneg hpos
    have hk_ge : ∀ Δ, 1 ≤ seqK K Δ := fun Δ => Nat.le_trans hK (le_seqK_left K Δ)
    have hstep2 : LtK (seqK K Γ) (towerOmega (2 * rk + 2) ++ oneOT) (towerOmega (2 * (rk + 1) + 1)) := by
      have heq : 2 * (rk + 1) + 1 = (2 * rk + 2) + 1 := by omega
      rw [heq]; exact towerOmega_add_one_lt rules (hk_ge Γ)
    refine .or hpos (.lt hstep2) ?_
    have hstep1 : LtK (seqK K (B :: C :: Γ))
        (towerOmega (2 * rk + 1) ++ oneOT) (towerOmega (2 * rk + 2)) :=
      towerOmega_add_one_lt rules (hk_ge _)
    refine .and (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hneg))
      (hasOmega_towerOmega (by omega))
      (.refl _) (.refl _) (.lt hstep1) ?_ ?_
    · exact ihB hK List.mem_cons_self (List.mem_cons_of_mem _ List.mem_cons_self)
    · exact ihC hK List.mem_cons_self
        (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
  | @all0 rk f _ ihf =>
    intro r K Γ hK hneg hpos
    have hk_ge : ∀ Δ, 1 ≤ seqK K Δ := fun Δ => Nat.le_trans hK (le_seqK_left K Δ)
    have hstep2 : ∀ n, LeK (seqK K (f n :: Γ))
        (towerOmega (2 * rk + 2) ++ oneOT) (towerOmega (2 * (rk + 1) + 1)) := fun n => by
      have heq : 2 * (rk + 1) + 1 = (2 * rk + 2) + 1 := by omega
      rw [heq]; exact .lt (towerOmega_add_one_lt rules (hk_ge _))
    refine .all0 hpos hstep2 (fun n => ?_)
    have hstep1 : LeK (seqK K (f n :: Γ))
        (towerOmega (2 * rk + 1) ++ oneOT) (towerOmega (2 * rk + 2)) :=
      .lt (towerOmega_add_one_lt rules (hk_ge _))
    refine .ex0 (n := n) (List.mem_cons_of_mem _ hneg) hstep1 ?_
    exact ihf n hK List.mem_cons_self (List.mem_cons_of_mem _ List.mem_cons_self)
  | @ex0 rk f _ ihf =>
    intro r K Γ hK hneg hpos
    have hk_ge : ∀ Δ, 1 ≤ seqK K Δ := fun Δ => Nat.le_trans hK (le_seqK_left K Δ)
    have hstep2 : ∀ n, LeK (seqK K ((f n).neg :: Γ))
        (towerOmega (2 * rk + 2) ++ oneOT) (towerOmega (2 * (rk + 1) + 1)) := fun n => by
      have heq : 2 * (rk + 1) + 1 = (2 * rk + 2) + 1 := by omega
      rw [heq]; exact .lt (towerOmega_add_one_lt rules (hk_ge _))
    refine .all0 hneg hstep2 (fun n => ?_)
    have hstep1 : LeK (seqK K ((f n).neg :: Γ))
        (towerOmega (2 * rk + 1) ++ oneOT) (towerOmega (2 * rk + 2)) :=
      .lt (towerOmega_add_one_lt rules (hk_ge _))
    refine .ex0 (n := n) (List.mem_cons_of_mem _ hpos) hstep1 ?_
    exact ihf n hK (List.mem_cons_of_mem _ List.mem_cons_self) List.mem_cons_self
  | @all1 rk F _ ihF =>
    intro r K Γ hK hneg hpos
    have hk_ge : ∀ Δ, 1 ≤ seqK K Δ := fun Δ => Nat.le_trans hK (le_seqK_left K Δ)
    have hstep2 : ∀ S, LeK (seqK K (F S :: Γ))
        (towerOmega (2 * rk + 2) ++ oneOT) (towerOmega (2 * (rk + 1) + 1)) := fun S => by
      have heq : 2 * (rk + 1) + 1 = (2 * rk + 2) + 1 := by omega
      rw [heq]; exact .lt (towerOmega_add_one_lt rules (hk_ge _))
    refine .all1 hpos hstep2 (fun S => ?_)
    have hstep1 : LeK (seqK K (F S :: Γ))
        (towerOmega (2 * rk + 1) ++ oneOT) (towerOmega (2 * rk + 2)) :=
      .lt (towerOmega_add_one_lt rules (hk_ge _))
    refine .ex1 (S := S) (List.mem_cons_of_mem _ hneg) hstep1 ?_
    exact ihF S hK List.mem_cons_self (List.mem_cons_of_mem _ List.mem_cons_self)
  | @ex1 rk F _ ihF =>
    intro r K Γ hK hneg hpos
    have hk_ge : ∀ Δ, 1 ≤ seqK K Δ := fun Δ => Nat.le_trans hK (le_seqK_left K Δ)
    have hstep2 : ∀ S, LeK (seqK K ((F S).neg :: Γ))
        (towerOmega (2 * rk + 2) ++ oneOT) (towerOmega (2 * (rk + 1) + 1)) := fun S => by
      have heq : 2 * (rk + 1) + 1 = (2 * rk + 2) + 1 := by omega
      rw [heq]; exact .lt (towerOmega_add_one_lt rules (hk_ge _))
    refine .all1 hneg hstep2 (fun S => ?_)
    have hstep1 : LeK (seqK K ((F S).neg :: Γ))
        (towerOmega (2 * rk + 1) ++ oneOT) (towerOmega (2 * rk + 2)) :=
      .lt (towerOmega_add_one_lt rules (hk_ge _))
    refine .ex1 (S := S) (List.mem_cons_of_mem _ hpos) hstep1 ?_
    exact ihF S hK (List.mem_cons_of_mem _ List.mem_cons_self) List.mem_cons_self

end BuchholzOrdinals.ProofTheory

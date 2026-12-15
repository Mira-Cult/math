import BuchholzOrdinals.License

/-!
# Parametric Ordinal Notation & Interface Definitions (`LtK`, `LeK`, `R`, `OrdRules`)

Provides the Buchholz (1987) §§1–3 definitions parameterized over `[HydraRule]`:
1. Shorthand constructors `dNat`, `dOm`, `cTower`, and `HasOmega`.
2. Weakened comparison relations `LtK k c a` (`c ≺_k a`) and `LeK k c a` (`c ≤_k a`)
   with typed comparison family `d_k(a) = { D_u(e) : e ≠ [] ∨ a[0] = [] }`.
3. `T_0` accessibility relation `T0Rel` and operational final-age function `R a x` (`R_a(x)`).
4. Complete theorem bundle `OrdRules [HydraRule]` decoupling `Ordinal/*` proofs from
   `ProofTheory/*` proofs across every licensed Hydra rule (including `pDom_even_pass`,
   `pDom_even_capture`, and `stepConstP_even_nonbare` for `§4.6` collapsing).
-/
set_option autoImplicit false

namespace BuchholzOrdinals.Ordinal

open PALogic.Spec
open BuchholzOrdinals

/-! ## 1. Term Helpers and `Ω`-Bearing Filter -/

def dNat (j : Nat) (b : OT) : OT := [.D (.fin j) b]

def dOm (b : OT) : OT := [.D .omega b]

/-- Canonical proof-extraction tower `c^r = D_0(D_Ω^{r+1}(0)) = seed (r + 1)`. -/
def cTower (r : Nat) : OT := seed (r + 1)

def HasOmega (a : OT) : Prop := hasOmegaOT a = true

/-! ## 2. Weakened Comparison Relation `≺_k` (`LtK`) and `≤_k` (`LeK`) -/

mutual
inductive LtK [HydraRule] (k : Nat) : OT → OT → Prop where
  | stepConst {c a : OT} :
      (otDom a = .one ∨ otDom a = .fan2) →
      LeK k c (stepConstOT a) →
      LtK k c a
  | stepOmega {c a : OT} :
      otDom a = .omega →
      LeK k c (stepOmegaOT (k - 1) a) →
      LtK k c a
  | stepTyped {c a : OT} {u : Nat} :
      otDom a = .typed u →
      (∀ e : OT, (e ≠ [] ∨ subTypedOT [] a = []) →
        LeK k c (subTypedOT [.D (.fin u) e] a)) →
      LtK k c a

inductive LeK [HydraRule] (k : Nat) : OT → OT → Prop where
  | refl (a : OT) : LeK k a a
  | lt {c a : OT} : LtK k c a → LeK k c a
end

/-! ## 3. Operational `T_0` Relation `T0Rel` and Final Age Function `R_a(x)` -/

/-- One operational Hydra reduction step `(b ≺ a)` on `T_0`, branching over all numeric
    replacements `m : Nat` at `Dom.omega`. -/
def T0Rel [HydraRule] (b a : OT) : Prop :=
  ((otDom a = .one ∨ otDom a = .fan2) ∧ b = stepConstOT a) ∨
  (otDom a = .omega ∧ ∃ m : Nat, b = stepOmegaOT m a)

/-- Well-founded recursion computing the final 1-based age `R_a(x)` (`x = 1 + p / 2`)
    for any `T0Rel`-accessible term `a : OT`. -/
def finalAge [HydraRule] (a : OT) (h : Acc T0Rel a) : Nat → Nat :=
  @Acc.rec OT T0Rel (fun _ _ => Nat → Nat)
    (fun a _ ih x =>
      if h1 : otDom a = .one ∨ otDom a = .fan2 then
        ih (stepConstOT a) (.inl ⟨h1, rfl⟩) x
      else if h2 : otDom a = .omega then
        ih (stepOmegaOT (x - 1) a) (.inr ⟨h2, x - 1, rfl⟩) (x + 1)
      else
        x)
    a h

theorem finalAge_eq [HydraRule] (a : OT) (h : Acc T0Rel a) (x : Nat) :
    finalAge a h x =
      if h1 : otDom a = .one ∨ otDom a = .fan2 then
        finalAge (stepConstOT a) (h.inv (.inl ⟨h1, rfl⟩)) x
      else if h2 : otDom a = .omega then
        finalAge (stepOmegaOT (x - 1) a) (h.inv (.inr ⟨h2, x - 1, rfl⟩)) (x + 1)
      else
        x := by
  cases h
  rfl

theorem finalAge_irrel [HydraRule] (a : OT) (h1 h2 : Acc T0Rel a) (x : Nat) :
    finalAge a h1 x = finalAge a h2 x := by
  have : h1 = h2 := Subsingleton.elim h1 h2
  rw [this]

/-- Total wrapper `R a x` (`R_a(x)`) for the Hydra final-age function on `OT`. -/
noncomputable def R [HydraRule] (a : OT) (x : Nat) : Nat :=
  open Classical in
  if h : Acc T0Rel a then finalAge a h x else x

/-! ## 4. Clean Interface Bundle (`OrdRules`) Between `Ordinal/*` and `ProofTheory/*` -/

structure OrdRules [HydraRule] : Prop where
  -- Order transitivity & monotonicity
  ltK_of_ltK_of_leK : ∀ {k : Nat} {a b c : OT}, LtK k a b → LeK k b c → LtK k a c
  ltK_of_leK_of_ltK : ∀ {k : Nat} {a b c : OT}, LeK k a b → LtK k b c → LtK k a c
  leK_trans : ∀ {k : Nat} {a b c : OT}, LeK k a b → LeK k b c → LeK k a c
  ltK_mono_k : ∀ {k1 k2 : Nat} {a b : OT}, k1 ≤ k2 → LtK k1 a b → LtK k2 a b
  leK_mono_k : ∀ {k1 k2 : Nat} {a b : OT}, k1 ≤ k2 → LeK k1 a b → LeK k2 a b
  -- Structural concatenation & wrapper transport
  ltK_add_left : ∀ {k : Nat} (A : OT) {b c : OT}, LtK k b c → LtK k (A ++ b) (A ++ c)
  leK_add_left : ∀ {k : Nat} (A : OT) {b c : OT}, LeK k b c → LeK k (A ++ b) (A ++ c)
  ltK_append_nonempty : ∀ {k : Nat} (A : OT) {b : OT}, b ≠ [] → LtK k A (A ++ b)
  ltK_D_mono : ∀ {k : Nat} (v : Label) {a b : OT}, LtK k a b → LtK k [.D v a] [.D v b]
  leK_D_mono : ∀ {k : Nat} (v : Label) {a b : OT}, LeK k a b → LeK k [.D v a] [.D v b]
  -- Fixed-prefix padding, two-copy fans, ladders, and polynomial `Ω`-copy reservoir
  fixed_prefix_pad : ∀ {k : Nat} {A b : OT},
    2 ≤ k → A ≠ [] → b ≠ [] → b ≠ oneOT → LeK k (A ++ twoOT) (A ++ b)
  d_succ_two_copies : ∀ (k : Nat) (v : Label) (b : OT),
    LtK k [.D v b, .D v b] [.D v (b ++ oneOT)]
  d_succ_pad : ∀ {k : Nat} (v : Label) {b : OT},
    2 ≤ k → [.D v b] ≠ oneOT → LtK k ([.D v b] ++ twoOT) [.D v (b ++ oneOT)]
  grade_ladder_pad : ∀ {k j : Nat} {A : OT},
    2 ≤ k → 1 ≤ j → A ≠ [] → LtK k (A ++ dNat j [] ++ twoOT) (A ++ dNat (j + 1) [])
  omega_promote : ∀ {k j : Nat} (A : OT),
    j + 1 ≤ k → LtK k (A ++ dNat j []) (A ++ dOm [])
  leK_dOm_zero : ∀ (k : Nat) (X : OT),
    LeK k (dOm []) (dOm X)
  towerOmega_double_lt : ∀ {k m : Nat},
    1 ≤ m → LtK k (towerOmega m ++ towerOmega m) (towerOmega (m + 1))
  -- `Ω`-bearing filter preservation
  hasOmega_of_leK : ∀ {k : Nat} {a b : OT}, LeK k a b → HasOmega a → HasOmega b
  hasOmega_of_ltK : ∀ {k : Nat} {a b : OT}, LtK k a b → HasOmega a → HasOmega b
  -- Even-grade collapsing and pass-through domain/step laws (`§4.6`)
  pDom_even_pass : ∀ {j i : Nat} {a : OT},
    a ≠ [] → otDom a = .typed (2 * i) → i < j →
    pDom (.D (.fin (2 * j)) a) = .typed (2 * i)
  pDom_even_capture : ∀ {j i : Nat} {a : OT},
    a ≠ [] → otDom a = .typed (2 * i) → j ≤ i →
    pDom (.D (.fin (2 * j)) a) = .fan2
  stepConstP_even_nonbare : ∀ {j i : Nat} {a : OT},
    a ≠ [] → otDom a = .typed (2 * i) → j ≤ i → subTypedOT [] a ≠ [] →
    stepConstOT [.D (.fin (2 * j)) a] =
      [.D (.fin (2 * j)) (subTypedOT [.D (.fin (2 * i)) (subTypedOT [] a)] a)]
  -- `T_0` accessibility & `R_a(x)` arithmetic properties (`§4.7`)
  inT0_acc : ∀ {a : OT}, InT0 a → Acc T0Rel a
  R_zero : ∀ (x : Nat), R [] x = x
  R_ge_self : ∀ {a : OT} (x : Nat), InT0 a → x ≤ R a x
  R_pos_omega : ∀ {a : OT} (x : Nat), InT0 a → HasOmega a → x + 1 ≤ R a x
  R_mono_arg : ∀ {a : OT} {x y : Nat}, InT0 a → 1 ≤ x → x ≤ y → R a x ≤ R a y
  R_mono_leK : ∀ {a b : OT} {k x : Nat},
    InT0 a → InT0 b → 1 ≤ k → k ≤ x → LeK k a b → R a x ≤ R b x
  R_append : ∀ {a b : OT} (x : Nat), InT0 a → InT0 b → R (a ++ b) x = R a (R b x)
  R_d0_succ : ∀ (b : OT) (x : Nat),
    R [.D (.fin 0) (b ++ oneOT)] x = R [.D (.fin 0) b] (R [.D (.fin 0) b] x)
  R_d0_succ2_ge : ∀ {b : OT} (x : Nat),
    HasOmega b → R [.D (.fin 0) b] x + 3 ≤ R [.D (.fin 0) (b ++ twoOT)] x
  R_d0_typed_capture : ∀ {a : OT} {u : Nat} (x : Nat),
    otDom a = .typed u → subTypedOT [] a ≠ [] →
    R [.D (.fin 0) a] x = R [.D (.fin 0) (subTypedOT [.D (.fin u) (subTypedOT [] a)] a)] x

end BuchholzOrdinals.Ordinal

import PAKit.ObjectConEmbed1

/-!
# Concrete `paOracle` Lazy-Row Step — Shared Helpers & Hilbert Cases 1–10 (`ObjectConEmbed2a`)

Exports inside `PAKit.Buchholz` (zero custom axioms):
1. Shared arithmetic, cap, ordinal, `NormLeP`, `Valid`, and `StepRes` helpers
   (reused by `ObjectConEmbed2b` for Cases 11–19 and assembly).
2. Existential-unpacking combinators (`withCloseFPos`, `withCloseFNeg`, `withCloseTConst`,
   `withRankF`, `withMaxN`, `withRep0`, `withRep1`, `withAddOne`, `withInstF`) plus `liftG`/`memG`.
3. Hilbert Cases 1–10 (`lazyRow_case1_mp` through `lazyRow_case10_eqSubst`), each producing
   `StepRes paOracle p Γ α r s`.
-/

namespace PAKit.Buchholz

open BeeperPA.Spec.PA BeeperPA.PAControls BeeperPA.Spec.TraceEncoding
open PAKit.ND PAKit.Code PAKit.Horn PAKit.CNF PAKit.CNFPeel PAKit.Peel
open StairCore.ObjectConPA (capTerm)

set_option autoImplicit false

private theorem tb8 {N : Nat} (hN : N ≤ 800) {t : Term} (ht : TermBelow N t) : TermBelow 800 t :=
  termBelow_mono hN ht

private theorem tbV (v : Nat) {N : Nat} (hv : v < N) : TermBelow N (.var v) := termBelow_var hv

private theorem ltOfLeLt {Γ : List Form} {a b c : Term} (h1 : Prov Γ (.le a b)) (h2 : Prov Γ (.lt b c)) :
    Prov Γ (.lt a c) :=
  ltOfSuccLe (leTransCtx (succLtSucc h1) (succLeOfLt h2))

private theorem ltOfLtLe {Γ : List Form} {a b c : Term} (h1 : Prov Γ (.lt a b)) (h2 : Prov Γ (.le b c)) :
    Prov Γ (.lt a c) :=
  ltOfSuccLe (leTransCtx (succLeOfLt h1) h2)

theorem liftG (Δ : List Form) {Γ : List Form} {q : Form} (hsub : ∀ f ∈ Δ, f ∈ Γ)
    (f : (∀ {φ}, Prov Δ φ → Prov Γ φ) → Prov Γ q) : Prov Γ q :=
  f (fun h => weakSub hsub h)

theorem memG {Γ : List Form} {a q : Form} (hm : a ∈ Γ)
    (f : Prov Γ a → Prov Γ q) : Prov Γ q :=
  f (assume hm)

/-! ## 1. Arithmetic, Cap, Ordinal, and `NormLeP` Helpers -/

theorem mul4_add_le_capOf {Γ : List Form} {k rb : Term} {c : Nat}
    (hle : Prov Γ (.le k rb)) (hc : c ≤ 32) :
    Prov Γ (.le (.add (.mul (.num 4) k) (.num c)) (capOf rb)) := by
  have h1 : Prov Γ (.le (.mul (.num 4) k) (.mul (.num 16) rb)) :=
    leTransCtx (mulLeMulL (.num 4) hle) (mulLeMulR rb (numLe (m := 4) (n := 16) (by omega)))
  exact leTransCtx (addLeAddR (.num c) h1) (addLeAddL (.mul (.num 16) rb) (numLe hc))

theorem rb_le_capOf {Γ : List Form} (rb : Term) : Prov Γ (.le rb (capOf rb)) := by
  have h1 : Prov Γ (.le rb (.mul (.num 16) rb)) :=
    leRwL _ (eqTrans (succMul .zero rb) (eqTrans (congrAddL rb (zeroMul rb)) (zeroAdd rb)))
      (mulLeMulR rb (numLe (m := 1) (n := 16) (by omega)))
  exact leTransCtx h1 (leftLeAdd (.mul (.num 16) rb) (.num 32))

theorem succ_lt_capOf_of_le {Γ : List Form} {k rb : Term} (hle : Prov Γ (.le k rb)) :
    Prov Γ (.lt (.succ k) (capOf rb)) := by
  have h4 : Prov Γ (.le k (.mul (.num 4) k)) :=
    leRwL _ (eqTrans (succMul .zero k) (eqTrans (congrAddL k (zeroMul k)) (zeroAdd k)))
      (mulLeMulR k (numLe (m := 1) (n := 4) (by omega)))
  have h1 : Prov Γ (.le (.succ k) (.add (.mul (.num 4) k) (.num 1))) :=
    leRwR _ (eqSymm (eqTrans (addSucc (.mul (.num 4) k) .zero) (congrSucc (addZero _)))) (succLtSucc h4)
  have h2 : Prov Γ (.lt (.add (.mul (.num 4) k) (.num 1)) (.add (.mul (.num 4) k) (.num 2))) :=
    ltRwR _ (eqSymm (addSucc (.mul (.num 4) k) (.num 1))) (ltSuccSelf _)
  exact ltOfLeLt h1 (ltOfLtLe h2 (mul4_add_le_capOf hle (by omega)))

theorem le_impO_left {Γ : List Form} (a b : Term) : Prov Γ (.le a (impO a b)) :=
  leOfLt (ltTransCtx (pair_fst_lt a b) (tag_arg_lt 2 (pairT a b)))

theorem le_impO_right {Γ : List Form} (a b : Term) : Prov Γ (.le b (impO a b)) :=
  leOfLt (ltTransCtx (pair_snd_lt a b) (tag_arg_lt 2 (pairT a b)))

theorem le_negO {Γ : List Form} (a : Term) : Prov Γ (.le a (negO a)) :=
  leOfLt (tag_arg_lt 3 a)

theorem le_allO_body {Γ : List Form} (x a : Term) : Prov Γ (.le a (allO x a)) :=
  leOfLt (ltTransCtx (pair_snd_lt x a) (tag_arg_lt 4 (pairT x a)))

theorem normLeP_4mul_add_of_cap {Γ : List Form} {p ctx cap rb k β s : Term} {c : Nat}
    (hp : TermBelow 800 p) (hctx : TermBelow 800 ctx) (hcap : TermBelow 800 cap)
    (hk : TermBelow 800 k) (hβ : TermBelow 800 β) (hs : TermBelow 800 s)
    (hep : Prov Γ (.eq p (pairT ctx cap))) (hcapEq : Prov Γ (.eq cap (capOf rb)))
    (hrep : Prov Γ (RepeatOmegaO zeroO (.add (.mul (.num 4) k) (.num c)) β))
    (hle : Prov Γ (.le k rb)) (hc : c ≤ 32) :
    Prov Γ (NormLeP p β s) :=
  normLeP_repeatOmegaO_zero_of_pair hp hctx hcap (termBelow_add (termBelow_mul (termBelow_num 800 4) hk) (termBelow_num 800 c)) hβ hs
    hep hrep
    (leTransCtx (leRwR _ (eqSymm hcapEq) (mul4_add_le_capOf hle hc))
      (leTransCtx (leftLeAdd cap (.num 4)) (rightLeAdd s (.add cap (.num 4)))))

theorem normLeP_finiteNum_of_cap {Γ : List Form} {p ctx cap rb s : Term} {n : Nat}
    (hp : TermBelow 800 p) (hctx : TermBelow 800 ctx) (hcap : TermBelow 800 cap) (hs : TermBelow 800 s)
    (hep : Prov Γ (.eq p (pairT ctx cap))) (hcapEq : Prov Γ (.eq cap (capOf rb))) (hn : n ≤ 32) :
    Prov Γ (NormLeP p (finiteNum n) s) :=
  normLeP_repeatOmegaO_zero_of_pair hp hctx hcap (termBelow_num 800 n) (termBelow_finiteNum 800 n) hs
    hep (repeatOmegaO_zero_finiteNum n)
    (leTransCtx (leRwR _ (eqSymm hcapEq) (leTransCtx (numLe hn) (rightLeAdd (.mul (.num 16) rb) (.num 32))))
      (leTransCtx (leftLeAdd cap (.num 4)) (rightLeAdd s (.add cap (.num 4)))))

theorem repeatOmegaO_zero_lt_repeatOmegaO_one {Γ : List Form} {m β k α : Term}
    (hm : TermBelow 800 m) (hβ : TermBelow 800 β) (hk : TermBelow 800 k) (hα : TermBelow 800 α)
    (h0 : Prov Γ (RepeatOmegaO zeroO m β)) (h1 : Prov Γ (RepeatOmegaO oneO k α))
    (hpos : Prov Γ (.lt .zero k)) : Prov Γ (LtO β α) := by
  have hLtW : Prov Γ (LtO β omegaO) := repeatOmegaO_zero_lt_omegaO hm hβ h0
  have hRep1 : Prov Γ (RepeatOmegaO oneO (.num 1) omegaO) :=
    repeatOmegaO_succ (termBelow_oneO 800) (termBelow_zero 800) (termBelow_zeroO 800) (repeatOmegaO_zero (termBelow_oneO 800))
  have hLeW : Prov Γ (LeO omegaO α) :=
    repeatOmegaO_le_of_le (termBelow_oneO 800) (termBelow_num 800 1) hk (termBelow_omegaO 800) hα
      isRawE0_one (succLeOfLt hpos) hRep1 h1
  exact orE hLeW
    (ltO_trans hβ (termBelow_omegaO 800) hα (weakHead hLtW) assumeHead)
    (ltO_congr hβ (termBelow_omegaO 800) hβ hα (eqRefl _) assumeHead (weakHead hLtW))

theorem rowOrdCount_pos {Γ : List Form} (i : Term) : Prov Γ (.lt .zero (rowOrdCount i)) :=
  ltRwR .zero (eqSymm (addSucc (.add i i) (.num 1))) (zeroLtSucc _)

theorem rowOrdCount_lt_mid_of_lt {Γ : List Form} {j i : Term} (hlt : Prov Γ (.lt j i)) :
    Prov Γ (.lt (rowOrdCount j) (.add (.add i i) (.num 1))) := by
  have h1 : Prov Γ (.le (.succ j) i) := succLeOfLt hlt
  have h2 : Prov Γ (.le (.add (.succ j) (.succ j)) (.add i i)) :=
    leTransCtx (addLeAddR (.succ j) h1) (addLeAddL i h1)
  have hEq : Prov Γ (.eq (.add (.succ j) (.succ j)) (rowOrdCount j)) :=
    eqTrans (succAdd j (.succ j)) (eqTrans (congrSucc (addSucc j j))
      (eqSymm (eqTrans (addSucc (.add j j) (.num 1)) (congrSucc (eqTrans (addSucc (.add j j) .zero) (congrSucc (addZero _)))))))
  exact ltOfLeLt (leRwL _ hEq h2)
    (ltRwR _ (eqSymm (eqTrans (addSucc (.add i i) .zero) (congrSucc (addZero _)))) (ltSuccSelf _))

theorem rowOrdCount_mid_lt {Γ : List Form} (i : Term) :
    Prov Γ (.lt (.add (.add i i) (.num 1)) (rowOrdCount i)) :=
  ltRwR _ (eqSymm (addSucc (.add i i) (.num 1))) (ltSuccSelf _)

theorem repeatOmegaO_one_normLeP_of_le {Γ : List Form} {p ctx cap k1 α k2 β s : Term}
    (hp : TermBelow 800 p) (hctx : TermBelow 800 ctx) (hcap : TermBelow 800 cap)
    (hk1 : TermBelow 800 k1) (hα : TermBelow 800 α) (hk2 : TermBelow 800 k2) (hβ : TermBelow 800 β) (hs : TermBelow 800 s)
    (hep : Prov Γ (.eq p (pairT ctx cap))) (hnorm : Prov Γ (NormLeP p α s))
    (h1 : Prov Γ (RepeatOmegaO oneO k1 α)) (h2 : Prov Γ (RepeatOmegaO oneO k2 β))
    (hle : Prov Γ (.le k2 k1)) : Prov Γ (NormLeP p β s) := by
  have hN1 : Prov Γ (NormLeO α (.add s (.add cap (.num 4)))) :=
    normLeP_elim hctx hcap hα hs (normLeP_congr hp hα hs (termBelow_pairT hctx hcap) hα hs hep (eqRefl _) (eqRefl _) hnorm)
  have hk1Le : Prov Γ (.le k1 (.add s (.add cap (.num 4)))) :=
    repeatOmegaO_normLe_inv (termBelow_oneO 800) hk1 hα (termBelow_add hs (termBelow_add hcap (termBelow_num 800 4))) h1 hN1
  have h1LeM : Prov Γ (.le (.num 1) (.add s (.add cap (.num 4)))) :=
    leTransCtx (numLe (m := 1) (n := 4) (by omega)) (leTransCtx (rightLeAdd cap (.num 4)) (rightLeAdd s (.add cap (.num 4))))
  have hN2 : Prov Γ (NormLeO β (.add s (.add cap (.num 4)))) :=
    repeatOmegaO_one_normLe hk2 hβ (termBelow_add hs (termBelow_add hcap (termBelow_num 800 4)))
      h2 h1LeM (leTransCtx hle hk1Le)
  exact normLeP_congr (termBelow_pairT hctx hcap) hβ hs hp hβ hs (eqSymm hep) (eqRefl _) (eqRefl _)
    (normLeP_intro hctx hcap hβ hs hN2)

theorem repeatOmegaO_one_addOne_normLeP_of_lt {Γ : List Form} {p ctx cap k1 α k2 ω2 β s : Term}
    (hp : TermBelow 800 p) (hctx : TermBelow 800 ctx) (hcap : TermBelow 800 cap)
    (hk1 : TermBelow 800 k1) (hα : TermBelow 800 α) (hk2 : TermBelow 800 k2)
    (hω2 : TermBelow 800 ω2) (hβ : TermBelow 800 β) (hs : TermBelow 800 s)
    (hep : Prov Γ (.eq p (pairT ctx cap))) (hnorm : Prov Γ (NormLeP p α s))
    (h1 : Prov Γ (RepeatOmegaO oneO k1 α)) (h2 : Prov Γ (RepeatOmegaO oneO k2 ω2))
    (hadd : Prov Γ (AddO ω2 oneO β)) (hpos : Prov Γ (.lt .zero k2)) (hlt : Prov Γ (.lt k2 k1)) :
    Prov Γ (NormLeP p β s) := by
  have hN1 : Prov Γ (NormLeO α (.add s (.add cap (.num 4)))) :=
    normLeP_elim hctx hcap hα hs (normLeP_congr hp hα hs (termBelow_pairT hctx hcap) hα hs hep (eqRefl _) (eqRefl _) hnorm)
  have hk1Le : Prov Γ (.le k1 (.add s (.add cap (.num 4)))) :=
    repeatOmegaO_normLe_inv (termBelow_oneO 800) hk1 hα (termBelow_add hs (termBelow_add hcap (termBelow_num 800 4))) h1 hN1
  have hNω2 : Prov Γ (NormLeO ω2 k2) :=
    repeatOmegaO_one_normLe hk2 hω2 hk2 h2 (succLeOfLt hpos) (leRefl k2)
  have hCnfω2 : Prov Γ (IsCNF ω2) := repeatOmegaO_isCNF (termBelow_oneO 800) hk2 hω2 isCNF_one h2
  have hNβS : Prov Γ (NormLeO β (.succ k2)) :=
    normLeO_addOne hω2 hk2 hβ (isCNF_to_raw hω2 hCnfω2) hNω2 hadd
  have hNβ : Prov Γ (NormLeO β (.add s (.add cap (.num 4)))) :=
    normLeO_mono hβ (termBelow_succ hk2) (termBelow_add hs (termBelow_add hcap (termBelow_num 800 4)))
      (isCNF_to_raw hβ (addO_isCNF hω2 (termBelow_oneO 800) hβ hCnfω2 isCNF_one hadd))
      (leTransCtx (succLeOfLt hlt) hk1Le) hNβS
  exact normLeP_congr (termBelow_pairT hctx hcap) hβ hs hp hβ hs (eqSymm hep) (eqRefl _) (eqRefl _)
    (normLeP_intro hctx hcap hβ hs hNβ)

theorem repeatOmegaO_one_addOne_lt_of_lt {Γ : List Form} {k1 ω1 β k2 α : Term}
    (hk1 : TermBelow 800 k1) (hω1 : TermBelow 800 ω1) (hβ : TermBelow 800 β)
    (hk2 : TermBelow 800 k2) (hα : TermBelow 800 α)
    (h1 : Prov Γ (RepeatOmegaO oneO k1 ω1)) (hadd : Prov Γ (AddO ω1 oneO β))
    (h2 : Prov Γ (RepeatOmegaO oneO k2 α)) (hlt : Prov Γ (.lt k1 k2)) : Prov Γ (LtO β α) := by
  have hSucc : Prov Γ (RepeatOmegaO oneO (.succ k1) (consO oneO ω1)) :=
    repeatOmegaO_succ (termBelow_oneO 800) hk1 hω1 h1
  have hLtS : Prov Γ (LtO β (consO oneO ω1)) :=
    repeatOmegaO_one_addOne_lt_succ hk1 hω1 hβ (termBelow_consO (termBelow_oneO 800) hω1) h1 hadd hSucc
  have hLe : Prov Γ (LeO (consO oneO ω1) α) :=
    repeatOmegaO_le_of_le (termBelow_oneO 800) (termBelow_succ hk1) hk2 (termBelow_consO (termBelow_oneO 800) hω1) hα
      isRawE0_one (succLeOfLt hlt) hSucc h2
  exact orE hLe
    (ltO_trans hβ (termBelow_consO (termBelow_oneO 800) hω1) hα (weakHead hLtS) assumeHead)
    (ltO_congr hβ (termBelow_consO (termBelow_oneO 800) hω1) hβ hα (eqRefl _) assumeHead (weakHead hLtS))

/-! ## 2. `Valid` & `StepRes` Finite-Ordinal Wrappers -/

theorem stepRes_of_finite {Δ : List Form} {p h Γ m β i α r s : Term}
    (hp : TermBelow 800 p) (hh : TermBelow 800 h) (hG : TermBelow 800 Γ)
    (hm : TermBelow 800 m) (hβ : TermBelow 800 β) (hi : TermBelow 800 i)
    (hα : TermBelow 800 α) (hr : TermBelow 800 r) (hs : TermBelow 800 s)
    (hval : Prov Δ (Valid paOracle p h Γ β r s))
    (hrepβ : Prov Δ (RepeatOmegaO zeroO m β))
    (hrepα : Prov Δ (RepeatOmegaO oneO (rowOrdCount i) α))
    (hnormα : Prov Δ (NormLeP p α s)) :
    Prov Δ (StepRes paOracle p Γ α r s) :=
  stepRes_intro paOracle hp hh hG hα hβ hr hs hs hval
    (repeatOmegaO_zero_lt_repeatOmegaO_one hm hβ (termBelow_rowOrdCount hi) hα hrepβ hrepα (rowOrdCount_pos i))
    (leRefl s) (stepBoundP_self_of_normLeP hp hα hs hnormα)

theorem stepRes_of_finiteNum {Δ : List Form} {p h Γ i α r s : Term} {n : Nat}
    (hp : TermBelow 800 p) (hh : TermBelow 800 h) (hG : TermBelow 800 Γ)
    (hi : TermBelow 800 i) (hα : TermBelow 800 α) (hr : TermBelow 800 r) (hs : TermBelow 800 s)
    (hval : Prov Δ (Valid paOracle p h Γ (finiteNum n) r s))
    (hrepα : Prov Δ (RepeatOmegaO oneO (rowOrdCount i) α))
    (hnormα : Prov Δ (NormLeP p α s)) :
    Prov Δ (StepRes paOracle p Γ α r s) :=
  stepRes_of_finite hp hh hG (termBelow_num 800 n) (termBelow_finiteNum 800 n) hi hα hr hs
    hval (repeatOmegaO_zero_finiteNum n) hrepα hnormα

theorem valid_lazyId_at {Δ : List Form} {p f nf k Γ β r s : Term}
    (hp : TermBelow 800 p) (hf : TermBelow 800 f) (hnf : TermBelow 800 nf) (hk : TermBelow 800 k)
    (hG : TermBelow 800 Γ) (hβ : TermBelow 800 β) (hr : TermBelow 800 r) (hs : TermBelow 800 s)
    (hnorm : Prov Δ (NormLeP p β s)) (hok : Prov Δ (FormOk nilL f)) (hneg : Prov Δ (NegF f nf))
    (hm1 : Prov Δ (MemL f Γ)) (hm2 : Prov Δ (MemL nf Γ)) (hrk : Prov Δ (RankF f k))
    (hrep : Prov Δ (RepeatOmegaO zeroO (.add (.mul (.num 4) k) (.num 2)) β)) :
    Prov Δ (Valid paOracle p (pLazy (tagLazyId f)) Γ β r s) :=
  valid_lazy paOracle hp (termBelow_tagLazyId hf) hG hβ hr hs
    (repeatOmegaO_isCNF (termBelow_zeroO 800) (termBelow_add (termBelow_mul (termBelow_num 800 4) hk) (termBelow_num 800 2)) hβ isCNF_zero hrep)
    hnorm (paOracle_lazyLeaf_id hf hnf hk hG hβ hok hneg hm1 hm2 hrk hrep)

theorem addOneLt_finiteNum {Γ : List Form} {m n : Nat} (hmn : m + 1 < n) :
    Prov Γ (AddOneLt (finiteNum m) (finiteNum n)) :=
  repeatOmegaO_zero_addOneLt (termBelow_num 800 m) (termBelow_num 800 n)
    (termBelow_finiteNum 800 m) (termBelow_finiteNum 800 n)
    (numLt (m := m + 1) (n := n) hmn) (repeatOmegaO_zero_finiteNum m) (repeatOmegaO_zero_finiteNum n)

theorem ltO_finiteNum {Γ : List Form} {m n : Nat} (hmn : m < n) :
    Prov Γ (LtO (finiteNum m) (finiteNum n)) :=
  repeatOmegaO_lt_of_lt (termBelow_zeroO 800) (termBelow_num 800 m) (termBelow_num 800 n)
    (termBelow_finiteNum 800 m) (termBelow_finiteNum 800 n)
    isRawE0_zero (numLt hmn) (repeatOmegaO_zero_finiteNum m) (repeatOmegaO_zero_finiteNum n)

theorem addOneLt_4mul {Γ : List Form} {k β0 β1 : Term} {c0 c1 : Nat}
    (hk : TermBelow 800 k) (hβ0 : TermBelow 800 β0) (hβ1 : TermBelow 800 β1)
    (hc : c0 + 1 < c1)
    (h0 : Prov Γ (RepeatOmegaO zeroO (.add (.mul (.num 4) k) (.num c0)) β0))
    (h1 : Prov Γ (RepeatOmegaO zeroO (.add (.mul (.num 4) k) (.num c1)) β1)) :
    Prov Γ (AddOneLt β0 β1) := by
  have hlt : Prov Γ (.lt (.succ (.add (.mul (.num 4) k) (.num c0))) (.add (.mul (.num 4) k) (.num c1))) := by
    have hEq1 : Prov Γ (.eq (.succ (.add (.mul (.num 4) k) (.num c0))) (.add (.mul (.num 4) k) (.num (c0 + 1)))) :=
      eqSymm (addSucc (.mul (.num 4) k) (.num c0))
    have hLe : Prov Γ (.le (.add (.mul (.num 4) k) (.num (c0 + 1))) (.add (.mul (.num 4) k) (.num (c1 - 1)))) :=
      addLeAddL (.mul (.num 4) k) (numLe (m := c0 + 1) (n := c1 - 1) (by omega))
    have hStep : Prov Γ (.lt (.add (.mul (.num 4) k) (.num (c1 - 1))) (.add (.mul (.num 4) k) (.num c1))) := by
      have hS : Prov Γ (.eq (.succ (.add (.mul (.num 4) k) (.num (c1 - 1)))) (.add (.mul (.num 4) k) (.num ((c1 - 1) + 1)))) :=
        eqSymm (addSucc (.mul (.num 4) k) (.num (c1 - 1)))
      have hN : (c1 - 1) + 1 = c1 := by omega
      exact ltRwR _ (eqTrans hS (by rw [← hN]; exact eqRefl _)) (ltSuccSelf _)
    exact ltRwL _ (eqSymm hEq1) (ltOfLeLt hLe hStep)
  exact repeatOmegaO_zero_addOneLt
    (termBelow_add (termBelow_mul (termBelow_num 800 4) hk) (termBelow_num 800 c0))
    (termBelow_add (termBelow_mul (termBelow_num 800 4) hk) (termBelow_num 800 c1)) hβ0 hβ1 hlt h0 h1

theorem ltO_4mul_of_le {Γ : List Form} {k0 k1 β0 β1 : Term} {c0 c1 : Nat}
    (hk0 : TermBelow 800 k0) (hk1 : TermBelow 800 k1) (hβ0 : TermBelow 800 β0) (hβ1 : TermBelow 800 β1)
    (hkle : Prov Γ (.le k0 k1)) (hc : c0 < c1)
    (h0 : Prov Γ (RepeatOmegaO zeroO (.add (.mul (.num 4) k0) (.num c0)) β0))
    (h1 : Prov Γ (RepeatOmegaO zeroO (.add (.mul (.num 4) k1) (.num c1)) β1)) :
    Prov Γ (LtO β0 β1) := by
  have hlt : Prov Γ (.lt (.add (.mul (.num 4) k0) (.num c0)) (.add (.mul (.num 4) k1) (.num c1))) := by
    have hA : Prov Γ (.le (.add (.mul (.num 4) k0) (.num c0)) (.add (.mul (.num 4) k1) (.num (c1 - 1)))) :=
      leTransCtx (addLeAddR (.num c0) (mulLeMulL (.num 4) hkle))
        (addLeAddL (.mul (.num 4) k1) (numLe (m := c0) (n := c1 - 1) (by omega)))
    have hB : Prov Γ (.lt (.add (.mul (.num 4) k1) (.num (c1 - 1))) (.add (.mul (.num 4) k1) (.num c1))) := by
      have hS : Prov Γ (.eq (.succ (.add (.mul (.num 4) k1) (.num (c1 - 1)))) (.add (.mul (.num 4) k1) (.num ((c1 - 1) + 1)))) :=
        eqSymm (addSucc (.mul (.num 4) k1) (.num (c1 - 1)))
      have hN : (c1 - 1) + 1 = c1 := by omega
      exact ltRwR _ (eqTrans hS (by rw [← hN]; exact eqRefl _)) (ltSuccSelf _)
    exact ltOfLeLt hA hB
  exact repeatOmegaO_lt_of_lt (termBelow_zeroO 800)
    (termBelow_add (termBelow_mul (termBelow_num 800 4) hk0) (termBelow_num 800 c0))
    (termBelow_add (termBelow_mul (termBelow_num 800 4) hk1) (termBelow_num 800 c1))
    hβ0 hβ1 isRawE0_zero hlt h0 h1

theorem valid_or1_4mul {Δ : List Form} {p ctx cap rb a b d Γ k β0 β1 r s : Term} {c0 c1 : Nat}
    (hp : TermBelow 800 p) (hctx : TermBelow 800 ctx) (hcap : TermBelow 800 cap)
    (ha : TermBelow 800 a) (hb : TermBelow 800 b) (hd : TermBelow 800 d) (hG : TermBelow 800 Γ)
    (hk : TermBelow 800 k) (hβ0 : TermBelow 800 β0) (hβ1 : TermBelow 800 β1) (hr : TermBelow 800 r) (hs : TermBelow 800 s)
    (hep : Prov Δ (.eq p (pairT ctx cap))) (hcapEq : Prov Δ (.eq cap (capOf rb))) (hkle : Prov Δ (.le k rb))
    (hc : c0 + 1 < c1) (hc1 : c1 ≤ 32)
    (h0 : Prov Δ (RepeatOmegaO zeroO (.add (.mul (.num 4) k) (.num c0)) β0))
    (h1 : Prov Δ (RepeatOmegaO zeroO (.add (.mul (.num 4) k) (.num c1)) β1))
    (hmem : Prov Δ (MemL (orF a b) Γ)) (hok : Prov Δ (FormOk nilL (orF a b)))
    (hprem : Prov Δ (Valid paOracle p d (consL a Γ) β0 r s)) :
    Prov Δ (Valid paOracle p (pOr1 a b d) Γ β1 r s) :=
  valid_or1 paOracle hp ha hb hd hG hβ1 hβ0 hr hs
    (repeatOmegaO_isCNF (termBelow_zeroO 800) (termBelow_add (termBelow_mul (termBelow_num 800 4) hk) (termBelow_num 800 c1)) hβ1 isCNF_zero h1)
    (normLeP_4mul_add_of_cap hp hctx hcap hk hβ1 hs hep hcapEq h1 hkle hc1)
    hmem hok (addOneLt_4mul hk hβ0 hβ1 hc h0 h1) hprem

theorem valid_or2_4mul {Δ : List Form} {p ctx cap rb a b d Γ k β0 β1 r s : Term} {c0 c1 : Nat}
    (hp : TermBelow 800 p) (hctx : TermBelow 800 ctx) (hcap : TermBelow 800 cap)
    (ha : TermBelow 800 a) (hb : TermBelow 800 b) (hd : TermBelow 800 d) (hG : TermBelow 800 Γ)
    (hk : TermBelow 800 k) (hβ0 : TermBelow 800 β0) (hβ1 : TermBelow 800 β1) (hr : TermBelow 800 r) (hs : TermBelow 800 s)
    (hep : Prov Δ (.eq p (pairT ctx cap))) (hcapEq : Prov Δ (.eq cap (capOf rb))) (hkle : Prov Δ (.le k rb))
    (hc : c0 + 1 < c1) (hc1 : c1 ≤ 32)
    (h0 : Prov Δ (RepeatOmegaO zeroO (.add (.mul (.num 4) k) (.num c0)) β0))
    (h1 : Prov Δ (RepeatOmegaO zeroO (.add (.mul (.num 4) k) (.num c1)) β1))
    (hmem : Prov Δ (MemL (orF a b) Γ)) (hok : Prov Δ (FormOk nilL (orF a b)))
    (hprem : Prov Δ (Valid paOracle p d (consL b Γ) β0 r s)) :
    Prov Δ (Valid paOracle p (pOr2 a b d) Γ β1 r s) :=
  valid_or2 paOracle hp ha hb hd hG hβ1 hβ0 hr hs
    (repeatOmegaO_isCNF (termBelow_zeroO 800) (termBelow_add (termBelow_mul (termBelow_num 800 4) hk) (termBelow_num 800 c1)) hβ1 isCNF_zero h1)
    (normLeP_4mul_add_of_cap hp hctx hcap hk hβ1 hs hep hcapEq h1 hkle hc1)
    hmem hok (addOneLt_4mul hk hβ0 hβ1 hc h0 h1) hprem

/-! ## 3. Existential-Unpacking Combinators (Shared by `2a` and `2b`) -/

theorem closeT_closed_ex_const {Δ : List Form} {env t s : Term}
    (henv : TermBelow 800 env) (ht : TermBelow 800 t) (hs : TermBelow 800 s)
    (hT : Prov Δ (IsTermO t)) (hEo : Prov Δ (EnvOk nilL env)) (hEb : Prov Δ (EnvBound env s)) :
    Prov Δ (.ex fb0 (CloseT env t (constF (.var fb0)))) := by
  have hClosed : Derives (.all 0 (.all 1 (.all 2 (.imp (IsTermO (.var 1)) (.imp (EnvOk nilL (.var 0)) (.imp (EnvBound (.var 0) (.var 2))
      (.ex fb0 (CloseT (.var 0) (.var 1) (constF (.var fb0)))))))))) := by
    refine allI 0 (freshInCtx_nil _) (allI 1 (freshInCtx_nil _) (allI 2 (freshInCtx_nil _) (impI (impI (impI ?_)))))
    have hCtx3 : CtxFreeBelow 3 [EnvBound (.var 0) (.var 2), EnvOk nilL (.var 0), IsTermO (.var 1)] :=
      ctxFreeBelow_cons (allFreeBelow_horn envBoundBody_valid (termBelow_pairT (tbV 0 (by omega)) (tbV 2 (by omega))))
        (ctxFreeBelow_cons (fun z hz => by
          rcases envOk_freeVars nilL (.var 0) z hz with h | h <;> simp [Term.vars] at h; omega)
          (ctxFreeBelow_cons (allFreeBelow_horn isTermOBody_valid (tbV 1 (by omega))) (ctxFreeBelow_nil 3)))
    have hQ3 : AllFreeBelow 3 (.ex fb0 (CloseT (.var 0) (.var 1) (constF (.var fb0)))) :=
      allFreeBelow_ex fun z hz => by
        have h := (pair3T_vars (.var 0) (.var 1) (constF (.var fb0)) z).mp (hornDerivable_freeVars closeTBody_valid _ z hz)
        simp only [tagT_vars, Term.vars, List.mem_singleton] at h
        rcases h with rfl | rfl | rfl; exact Or.inr (by omega); exact Or.inr (by omega); exact Or.inl rfl
    refine exE1_low (N := 3) fb2 10 (closeT_total (tbV 1 (by omega)) (tbV 0 (by omega)) (tbV 2 (by omega)) (weakHead (weakHead assumeHead)) assumeHead)
      (by omega) ⟨by omega, by omega⟩ (closeT_boundIn _ _ _) hCtx3 hQ3
      (allFreeBelow_ex fun z hz => by
        have h := (pair3T_vars (.var 0) (.var 1) (.var fb2) z).mp (hornDerivable_freeVars closeTBody_valid _ z hz)
        simp only [Term.vars, List.mem_singleton] at h
        rcases h with rfl | rfl | rfl; exact Or.inr (by omega); exact Or.inr (by omega); exact Or.inl rfl) fun hCtx11 => ?_
    simp (disch := omega) only [closeT_subst (z := fb2) (Or.inl (by omega)), Term.subst, ↓reduceIte, if_neg] at hCtx11 ⊢
    refine useH (closeT_closed_isConst (tbV 0 (by omega)) (tbV 1 (by omega)) (tbV 10 (by omega)) assumeHead (weakHead (weakHead assumeHead))) fun hIc => ?_
    refine exE1_low fb0 11 hIc (by omega) ⟨by omega, by omega⟩ (allBoundIn_eq _ _ _ _) hCtx11 (allFreeBelow_mono (by omega) hQ3)
      (allFreeBelow_ex fun z hz => by
        simp only [Form.freeVars, List.mem_append, tagT_vars, Term.vars, List.mem_singleton] at hz
        rcases hz with rfl | rfl; exact Or.inr (by omega); exact Or.inl rfl) fun _ => ?_
    simp (disch := omega) only [Form.subst, tagT_subst, Term.subst, ↓reduceIte, if_neg]
    refine exI_b fb0 (.var 11) _ (closeT_boundIn _ _ _) (tbV 11 (by omega)) ?_
    simp (disch := omega) only [closeT_subst (z := fb0) (Or.inl (by omega)), tagT_subst, Term.subst, ↓reduceIte, if_neg]
    exact closeT_congr (tbV 0 (by omega)) (tbV 1 (by omega)) (tbV 10 (by omega)) (tbV 0 (by omega)) (tbV 1 (by omega)) (termBelow_constF (tbV 11 (by omega)))
      (eqRefl _) (eqRefl _) assumeHead (weakHead assumeHead)
  have hi := inst012 (Γ := Δ) hClosed
    (allBoundIn_imp (isTermO_boundIn _) (allBoundIn_imp (envOk_boundIn _ _) (allBoundIn_imp (envBound_boundIn _ _)
      (allBoundIn_ex (by omega) (by omega) (closeT_boundIn _ _ _))))) henv ht hs
  simp (disch := omega) only [Form.subst, form_subst_ex_ne (show fb0 ≠ 0 by omega), form_subst_ex_ne (show fb0 ≠ 1 by omega),
    form_subst_ex_ne (show fb0 ≠ 2 by omega), form_subst_ex_ne (show fb0 ≠ 906 by omega),
    form_subst_ex_ne (show fb0 ≠ 907 by omega), form_subst_ex_ne (show fb0 ≠ 908 by omega),
    isTermO_subst (x := 0) (Or.inl (by omega)), isTermO_subst (x := 1) (Or.inl (by omega)), isTermO_subst (x := 2) (Or.inl (by omega)),
    isTermO_subst (x := 906) (Or.inr (by omega)), isTermO_subst (x := 907) (Or.inr (by omega)), isTermO_subst (x := 908) (Or.inr (by omega)),
    envOk_subst (z := 0) (by omega) (Or.inl (by omega)), envOk_subst (z := 1) (by omega) (Or.inl (by omega)), envOk_subst (z := 2) (by omega) (Or.inl (by omega)),
    envOk_subst (z := 906) (by omega) (Or.inr (by omega)), envOk_subst (z := 907) (by omega) (Or.inr (by omega)), envOk_subst (z := 908) (by omega) (Or.inr (by omega)),
    envBound_subst (z := 0) (Or.inl (by omega)), envBound_subst (z := 1) (Or.inl (by omega)), envBound_subst (z := 2) (Or.inl (by omega)),
    envBound_subst (z := 906) (Or.inr (by omega)), envBound_subst (z := 907) (Or.inr (by omega)), envBound_subst (z := 908) (Or.inr (by omega)),
    closeT_subst (z := 0) (Or.inl (by omega)), closeT_subst (z := 1) (Or.inl (by omega)), closeT_subst (z := 2) (Or.inl (by omega)),
    closeT_subst (z := 906) (Or.inr (by omega)), closeT_subst (z := 907) (Or.inr (by omega)), closeT_subst (z := 908) (Or.inr (by omega)),
    tagT_subst, Term.subst, ↓reduceIte, if_neg, tb_sub_800 henv, tb_sub_800 ht] at hi
  exact impE (impE (impE hi hT) hEo) hEb

theorem withCloseTConst {Δ : List Form} {N : Nat} {env t s : Term} {q : Form}
    (hN : N < 800) (hΔ : CtxFreeBelow N Δ) (hq : AllFreeBelow N q)
    (henv : TermBelow N env) (ht : TermBelow N t) (hs : TermBelow 800 s)
    (hT : Prov Δ (IsTermO t)) (hEo : Prov Δ (EnvOk nilL env)) (hEb : Prov Δ (EnvBound env s))
    (hbody : CtxFreeBelow (N + 1) (CloseT env t (constF (.var N)) :: Δ) →
      Prov (CloseT env t (constF (.var N)) :: Δ) q) : Prov Δ q := by
  refine exE1_low fb0 N (closeT_closed_ex_const (tb8 (by omega) henv) (tb8 (by omega) ht) hs hT hEo hEb)
    (by omega) ⟨Nat.le_refl _, hN⟩ (closeT_boundIn _ _ _) hΔ hq
    (allFreeBelow_ex fun z hz => by
      have h := (pair3T_vars env t (constF (.var fb0)) z).mp (hornDerivable_freeVars closeTBody_valid _ z hz)
      simp only [tagT_vars, Term.vars, List.mem_singleton] at h
      rcases h with h | h | rfl
      · exact Or.inr (henv z h)
      · exact Or.inr (ht z h)
      · exact Or.inl rfl) fun hC => ?_
  simp (disch := omega) only [closeT_subst (z := fb0) (Or.inl (by omega)), tagT_subst, Term.subst, ↓reduceIte,
    tb_sub_800 (tb8 (by omega) henv), tb_sub_800 (tb8 (by omega) ht)] at hC ⊢
  exact hbody hC

theorem withCloseFPos {Δ : List Form} {N : Nat} {env a s : Term} {q : Form}
    (hN : N < 800) (hΔ : CtxFreeBelow N Δ) (hq : AllFreeBelow N q)
    (henv : TermBelow N env) (ha : TermBelow N a) (hs : TermBelow 800 s)
    (hF : Prov Δ (IsFormO a)) (hEb : Prov Δ (EnvBound env s))
    (hbody : CtxFreeBelow (N + 1) (CloseF .zero env a (.var N) :: Δ) →
      Prov (CloseF .zero env a (.var N) :: Δ) q) : Prov Δ q := by
  refine exE1_low fb2 N (closeF_total_pos (tb8 (by omega) ha) (tb8 (by omega) henv) hs hF hEb)
    (by omega) ⟨Nat.le_refl _, hN⟩ (closeF_boundIn _ _ _ _) hΔ hq
    (allFreeBelow_ex fun z hz => by
      have h := (pair4T_vars .zero env a (.var fb2) z).mp (hornDerivable_freeVars closeFBody_valid _ z hz)
      simp only [Term.vars, List.not_mem_nil, List.mem_singleton, false_or] at h
      rcases h with h | h | rfl
      · exact Or.inr (henv z h)
      · exact Or.inr (ha z h)
      · exact Or.inl rfl) fun hC => ?_
  simp (disch := omega) only [closeF_subst (z := fb2) (Or.inl (by omega)), Term.subst, ↓reduceIte,
    tb_sub_800 (tb8 (by omega) henv), tb_sub_800 (tb8 (by omega) ha)] at hC ⊢
  exact hbody hC

theorem withCloseFNeg {Δ : List Form} {N : Nat} {env a s : Term} {q : Form}
    (hN : N < 800) (hΔ : CtxFreeBelow N Δ) (hq : AllFreeBelow N q)
    (henv : TermBelow N env) (ha : TermBelow N a) (hs : TermBelow 800 s)
    (hF : Prov Δ (IsFormO a)) (hEb : Prov Δ (EnvBound env s))
    (hbody : CtxFreeBelow (N + 1) (CloseF (.succ .zero) env a (.var N) :: Δ) →
      Prov (CloseF (.succ .zero) env a (.var N) :: Δ) q) : Prov Δ q := by
  refine exE1_low fb2 N (closeF_total_neg (tb8 (by omega) ha) (tb8 (by omega) henv) hs hF hEb)
    (by omega) ⟨Nat.le_refl _, hN⟩ (closeF_boundIn _ _ _ _) hΔ hq
    (allFreeBelow_ex fun z hz => by
      have h := (pair4T_vars (.succ .zero) env a (.var fb2) z).mp (hornDerivable_freeVars closeFBody_valid _ z hz)
      simp only [Term.vars, List.not_mem_nil, List.mem_singleton, false_or] at h
      rcases h with h | h | rfl
      · exact Or.inr (henv z h)
      · exact Or.inr (ha z h)
      · exact Or.inl rfl) fun hC => ?_
  simp (disch := omega) only [closeF_subst (z := fb2) (Or.inl (by omega)), Term.subst, ↓reduceIte,
    tb_sub_800 (tb8 (by omega) henv), tb_sub_800 (tb8 (by omega) ha)] at hC ⊢
  exact hbody hC

theorem withRankF {Δ : List Form} {N : Nat} {vs a : Term} {q : Form}
    (hN : N < 800) (hΔ : CtxFreeBelow N Δ) (hq : AllFreeBelow N q)
    (hvs : TermBelow 800 vs) (ha : TermBelow N a)
    (hok : Prov Δ (FormOk vs a))
    (hbody : CtxFreeBelow (N + 1) (RankF a (.var N) :: Δ) →
      Prov (RankF a (.var N) :: Δ) q) : Prov Δ q := by
  refine exE1_low fb2 N (rankF_total hvs (tb8 (by omega) ha) hok)
    (by omega) ⟨Nat.le_refl _, hN⟩ (rankF_boundIn _ _) hΔ hq
    (allFreeBelow_ex fun z hz => by
      have h := (pairT_vars a (.var fb2) z).mp (hornDerivable_freeVars rankFBody_valid _ z hz)
      simp only [Term.vars, List.mem_singleton] at h
      rcases h with h | rfl; exact Or.inr (ha z h); exact Or.inl rfl) fun hC => ?_
  simp (disch := omega) only [rankF_subst (z := fb2) (Or.inl (by omega)), Term.subst, ↓reduceIte,
    tb_sub_800 (tb8 (by omega) ha)] at hC ⊢
  exact hbody hC

theorem withMaxN {Δ : List Form} {N : Nat} {a b : Term} {q : Form}
    (hN : N < 800) (hΔ : CtxFreeBelow N Δ) (hq : AllFreeBelow N q)
    (ha : TermBelow N a) (hb : TermBelow N b)
    (hbody : CtxFreeBelow (N + 1) (MaxN a b (.var N) :: Δ) →
      Prov (MaxN a b (.var N) :: Δ) q) : Prov Δ q := by
  refine exE1_low hv0 N (maxN_total (tb8 (by omega) ha) (tb8 (by omega) hb))
    (by omega) ⟨Nat.le_refl _, hN⟩ (maxN_boundIn _ _ _) hΔ hq
    (allFreeBelow_ex fun z hz => by
      simp only [MaxN, Form.or, Form.and, Form.le, Form.freeVars, List.mem_append, Term.vars, List.mem_singleton] at hz
      rcases hz with ((h | h) | (rfl | h)) | ((h | h) | (rfl | h))
      · exact Or.inr (ha z h)
      · exact Or.inr (hb z h)
      · exact Or.inl rfl
      · exact Or.inr (hb z h)
      · exact Or.inr (hb z h)
      · exact Or.inr (ha z h)
      · exact Or.inl rfl
      · exact Or.inr (ha z h)) fun hC => ?_
  simp (disch := omega) only [maxN_subst, Term.subst, ↓reduceIte,
    tb_sub_800 (tb8 (by omega) ha), tb_sub_800 (tb8 (by omega) hb)] at hC ⊢
  exact hbody hC

theorem withRep0 {Δ : List Form} {N : Nat} {k : Term} {q : Form}
    (hN : N < 800) (hΔ : CtxFreeBelow N Δ) (hq : AllFreeBelow N q)
    (hk : TermBelow N k)
    (hbody : CtxFreeBelow (N + 1) (RepeatOmegaO zeroO k (.var N) :: Δ) →
      Prov (RepeatOmegaO zeroO k (.var N) :: Δ) q) : Prov Δ q := by
  refine exE1_low hv0 N (repeatOmegaO_total (termBelow_zeroO 800) (tb8 (by omega) hk))
    (by omega) ⟨Nat.le_refl _, hN⟩ (repeatOmegaO_boundIn _ _ _) hΔ hq
    (allFreeBelow_ex fun z hz => by
      have h := (pair3T_vars zeroO k (.var hv0) z).mp (hornDerivable_freeVars repeatOmegaBody_valid _ z hz)
      simp only [Term.vars, List.not_mem_nil, List.mem_singleton, false_or] at h
      rcases h with h | rfl; exact Or.inr (hk z h); exact Or.inl rfl) fun hC => ?_
  simp (disch := omega) only [repeatOmegaO_subst (x := hv0) (Or.inl (by omega)), Term.subst, ↓reduceIte,
    tb_sub_800 (tb8 (by omega) hk)] at hC ⊢
  exact hbody hC

theorem withRep1 {Δ : List Form} {N : Nat} {k : Term} {q : Form}
    (hN : N < 800) (hΔ : CtxFreeBelow N Δ) (hq : AllFreeBelow N q)
    (hk : TermBelow N k)
    (hbody : CtxFreeBelow (N + 1) (RepeatOmegaO oneO k (.var N) :: Δ) →
      Prov (RepeatOmegaO oneO k (.var N) :: Δ) q) : Prov Δ q := by
  refine exE1_low hv0 N (repeatOmegaO_total (termBelow_oneO 800) (tb8 (by omega) hk))
    (by omega) ⟨Nat.le_refl _, hN⟩ (repeatOmegaO_boundIn _ _ _) hΔ hq
    (allFreeBelow_ex fun z hz => by
      have h := (pair3T_vars oneO k (.var hv0) z).mp (hornDerivable_freeVars repeatOmegaBody_valid _ z hz)
      simp only [consO_vars, Term.vars, List.not_mem_nil, List.mem_singleton, or_self, false_or] at h
      rcases h with h | rfl; exact Or.inr (hk z h); exact Or.inl rfl) fun hC => ?_
  simp (disch := omega) only [repeatOmegaO_subst (x := hv0) (Or.inl (by omega)), consO_subst, Term.subst, ↓reduceIte,
    tb_sub_800 (tb8 (by omega) hk)] at hC ⊢
  exact hbody hC

theorem withAddOne {Δ : List Form} {N : Nat} {a : Term} {q : Form}
    (hN : N < 800) (hΔ : CtxFreeBelow N Δ) (hq : AllFreeBelow N q)
    (ha : TermBelow N a) (hraw : Prov Δ (IsRawE0 a))
    (hbody : CtxFreeBelow (N + 1) (AddO a oneO (.var N) :: Δ) →
      Prov (AddO a oneO (.var N) :: Δ) q) : Prov Δ q := by
  refine exE1_low hv0 N (addO_total (tb8 (by omega) ha) (termBelow_oneO 800) hraw isRawE0_one)
    (by omega) ⟨Nat.le_refl _, hN⟩ (addO_boundIn _ _ _) hΔ hq
    (allFreeBelow_ex fun z hz => by
      have h := (pair3T_vars a oneO (.var hv0) z).mp (hornDerivable_freeVars addBody_valid _ z hz)
      simp only [consO_vars, Term.vars, List.not_mem_nil, List.mem_singleton, or_self, false_or] at h
      rcases h with h | rfl; exact Or.inr (ha z h); exact Or.inl rfl) fun hC => ?_
  simp (disch := omega) only [addO_subst (x := hv0) (Or.inl (by omega)), consO_subst, Term.subst, ↓reduceIte,
    tb_sub_800 (tb8 (by omega) ha)] at hC ⊢
  exact hbody hC

theorem withInstF {Δ : List Form} {N : Nat} {vs a x n : Term} {q : Form}
    (hN : N < 800) (hΔ : CtxFreeBelow N Δ) (hq : AllFreeBelow N q)
    (hvs : TermBelow 800 vs) (ha : TermBelow N a) (hx : TermBelow N x) (hn : TermBelow N n)
    (hok : Prov Δ (FormOk vs a))
    (hbody : CtxFreeBelow (N + 1) (InstF x n a (.var N) :: Δ) →
      Prov (InstF x n a (.var N) :: Δ) q) : Prov Δ q := by
  refine exE1_low fb2 N (instF_total hvs (tb8 (by omega) ha) (tb8 (by omega) hx) (tb8 (by omega) hn) hok)
    (by omega) ⟨Nat.le_refl _, hN⟩ (instF_boundIn _ _ _ _) hΔ hq
    (allFreeBelow_ex fun z hz => by
      have h := (pair4T_vars x n a (.var fb2) z).mp (hornDerivable_freeVars instFBody_valid _ z hz)
      simp only [Term.vars, List.mem_singleton] at h
      rcases h with h | h | h | rfl
      · exact Or.inr (hx z h)
      · exact Or.inr (hn z h)
      · exact Or.inr (ha z h)
      · exact Or.inl rfl) fun hC => ?_
  simp (disch := omega) only [instF_subst (z := fb2) (Or.inl (by omega)), Term.subst, ↓reduceIte,
    tb_sub_800 (tb8 (by omega) hx), tb_sub_800 (tb8 (by omega) hn), tb_sub_800 (tb8 (by omega) ha)] at hC ⊢
  exact hbody hC

/-! ## 4. Hilbert Cases 1–10 (`lazyRow_case1_mp` .. `lazyRow_case10_eqSubst`) -/

/-- Case 1 (MP): `p_o = b`, `j1 < i`, `j2 < i`, `CtxRowCap p j1 (impO a b) r`, `CtxRowCap p j2 a r`. -/
theorem lazyRow_case1_mp {Δ : List Form} {N : Nat}
    {p ctx cap rb i env p_o f Γ α r s a j1 j2 : Term}
    (hN : N + 16 ≤ 800) (hΔ : CtxFreeBelow N Δ)
    (hp : TermBelow N p) (hctx : TermBelow N ctx) (hcap : TermBelow N cap)
    (hi : TermBelow N i) (henv : TermBelow N env) (hpo : TermBelow N p_o)
    (hf : TermBelow N f) (hG : TermBelow N Γ) (hα : TermBelow N α) (hr : TermBelow N r) (hs : TermBelow N s)
    (ha : TermBelow N a) (hj1 : TermBelow N j1) (hj2 : TermBelow N j2)
    (hep : Prov Δ (.eq p (pairT ctx cap))) (hcapEq : Prov Δ (.eq cap (capOf rb))) (hcapLe : Prov Δ (.le cap r))
    (heo : Prov Δ (EnvOk nilL env)) (heb : Prov Δ (EnvBound env s))
    (hcl : Prov Δ (CloseF .zero env p_o f)) (hmem : Prov Δ (MemL f Γ))
    (hrepα : Prov Δ (RepeatOmegaO oneO (rowOrdCount i) α)) (hnormα : Prov Δ (NormLeP p α s))
    (hj1Lt : Prov Δ (.lt j1 i)) (hj2Lt : Prov Δ (.lt j2 i))
    (hctx1 : Prov Δ (CtxRowCap p j1 (impO a p_o) r)) (hctx2 : Prov Δ (CtxRowCap p j2 a r))
    (himpLe : Prov Δ (.le (impO a p_o) rb))
    (hFA : Prov Δ (IsFormO a)) (hFP : Prov Δ (IsFormO p_o)) :
    Prov Δ (StepRes paOracle p Γ α r s) := by
  have hQ : AllFreeBelow N (StepRes paOracle p Γ α r s) := allFreeBelow_stepRes paOracle hp hG hα hr hs
  -- N: a', N+1: na', N+2: nf
  refine withCloseFPos (by omega) hΔ hQ henv ha (tb8 (by omega) hs) hFA heb fun hΔ => ?_
  refine withCloseFNeg (by omega) hΔ (allFreeBelow_mono (by omega) hQ) (termBelow_mono (by omega) henv) (termBelow_mono (by omega) ha)
    (tb8 (by omega) hs) (weakHead hFA) (weakHead heb) fun hΔ => ?_
  refine withCloseFNeg (by omega) hΔ (allFreeBelow_mono (by omega) hQ) (termBelow_mono (by omega) henv) (termBelow_mono (by omega) hpo)
    (tb8 (by omega) hs) (weakHead (weakHead hFP)) (weakHead (weakHead heb)) fun hΔ => ?_
  -- N+3: ka (RankF na'), N+4: kf (RankF f), N+5: km (MaxN ka kf)
  refine useH (closeF_formOk (termBelow_num 800 1) (tb8 (by omega) henv) (tb8 (by omega) ha) (tbV (N + 1) (by omega)) (termBelow_nilL 800)
      (weakHead assumeHead) (weakHead (weakHead (weakHead heo)))) fun hOkNa' => ?_
  refine useH (closeF_formOk (termBelow_zero 800) (tb8 (by omega) henv) (tb8 (by omega) hpo) (tb8 (by omega) hf) (termBelow_nilL 800)
      (weakHead (weakHead (weakHead hcl))) (weakHead (weakHead (weakHead heo)))) fun hOkF => ?_
  refine withRankF (by omega) hΔ (allFreeBelow_mono (by omega) hQ) (termBelow_nilL 800) (tbV (N + 1) (by omega)) hOkNa' fun hΔ => ?_
  refine withRankF (by omega) hΔ (allFreeBelow_mono (by omega) hQ) (termBelow_nilL 800) (termBelow_mono (by omega) hf) (weakHead hOkF) fun hΔ => ?_
  refine withMaxN (by omega) hΔ (allFreeBelow_mono (by omega) hQ) (tbV (N + 3) (by omega)) (tbV (N + 4) (by omega)) fun hΔ => ?_
  -- N+6: βcut = ω*(2i+1), N+7: β1 = ω*(2j1+2), N+8: β2a = ω*(2j2+2), N+9: β2 = β2a + 1, N+10: β2b = 4*kf + 2
  refine withRep1 (by omega) hΔ (allFreeBelow_mono (by omega) hQ)
    (termBelow_add (termBelow_add (termBelow_mono (by omega) hi) (termBelow_mono (by omega) hi)) (termBelow_num _ 1)) fun hΔ => ?_
  refine withRep1 (by omega) hΔ (allFreeBelow_mono (by omega) hQ) (termBelow_rowOrdCount (termBelow_mono (by omega) hj1)) fun hΔ => ?_
  refine withRep1 (by omega) hΔ (allFreeBelow_mono (by omega) hQ) (termBelow_rowOrdCount (termBelow_mono (by omega) hj2)) fun hΔ => ?_
  refine useH (isCNF_to_raw (tbV (N + 8) (by omega)) (repeatOmegaO_isCNF (termBelow_oneO 800) (termBelow_rowOrdCount (tb8 (by omega) hj2)) (tbV (N + 8) (by omega)) isCNF_one assumeHead)) fun hRaw2a => ?_
  refine withAddOne (by omega) hΔ (allFreeBelow_mono (by omega) hQ) (tbV (N + 8) (by omega)) hRaw2a fun hΔ => ?_
  refine withRep0 (by omega) hΔ (allFreeBelow_mono (by omega) hQ)
    (termBelow_add (termBelow_mul (termBelow_num _ 4) (tbV (N + 4) (by omega))) (termBelow_num _ 2)) fun _ => ?_
  refine liftG Δ (by intro g hg; repeat (first | exact hg | apply List.mem_cons_of_mem)) fun w => ?_
  refine memG (a := CloseF .zero env a (.var N)) (by simp) fun hClA' => ?_
  refine memG (a := CloseF (.succ .zero) env a (.var (N + 1))) (by simp) fun hClNa' => ?_
  refine memG (a := CloseF (.succ .zero) env p_o (.var (N + 2))) (by simp) fun hClNf => ?_
  refine memG (a := RankF (.var (N + 1)) (.var (N + 3))) (by simp) fun hRkNa' => ?_
  refine memG (a := RankF f (.var (N + 4))) (by simp) fun hRkF => ?_
  refine memG (a := MaxN (.var (N + 3)) (.var (N + 4)) (.var (N + 5))) (by simp) fun hMax => ?_
  refine memG (a := RepeatOmegaO oneO (.add (.add i i) (.num 1)) (.var (N + 6))) (by simp) fun hBcut => ?_
  refine memG (a := RepeatOmegaO oneO (rowOrdCount j1) (.var (N + 7))) (by simp) fun hB1 => ?_
  refine memG (a := RepeatOmegaO oneO (rowOrdCount j2) (.var (N + 8))) (by simp) fun hB2a => ?_
  refine memG (a := AddO (.var (N + 8)) oneO (.var (N + 9))) (by simp) fun hB2 => ?_
  refine memG (a := RepeatOmegaO zeroO (.add (.mul (.num 4) (.var (N + 4))) (.num 2)) (.var (N + 10))) (by simp) fun hB2b => ?_
  have hOkA' := closeF_formOk (termBelow_zero 800) (tb8 (by omega) henv) (tb8 (by omega) ha) (tbV N (by omega)) (termBelow_nilL 800) hClA' (w heo)
  have hOkNa'' := closeF_formOk (termBelow_num 800 1) (tb8 (by omega) henv) (tb8 (by omega) ha) (tbV (N + 1) (by omega)) (termBelow_nilL 800) hClNa' (w heo)
  have hOkF' := closeF_formOk (termBelow_zero 800) (tb8 (by omega) henv) (tb8 (by omega) hpo) (tb8 (by omega) hf) (termBelow_nilL 800) (w hcl) (w heo)
  have hOkNf := closeF_formOk (termBelow_num 800 1) (tb8 (by omega) henv) (tb8 (by omega) hpo) (tbV (N + 2) (by omega)) (termBelow_nilL 800) hClNf (w heo)
  have hNegA' := negF_closeF (tb8 (by omega) henv) (tb8 (by omega) ha) (tbV N (by omega)) (tbV (N + 1) (by omega)) hClA' hClNa'
  have hNegF := negF_closeF (tb8 (by omega) henv) (tb8 (by omega) hpo) (tb8 (by omega) hf) (tbV (N + 2) (by omega)) (w hcl) hClNf
  have hClImp := closeF_imp_pos (tb8 (by omega) henv) (tb8 (by omega) ha) (tb8 (by omega) hpo) (tbV (N + 1) (by omega)) (tb8 (by omega) hf) hClNa' (w hcl)
  have hKaLe := leTransCtx (closeF_rankF_le (termBelow_num 800 1) (tb8 (by omega) henv) (tb8 (by omega) ha) (tbV (N + 1) (by omega)) (tbV (N + 3) (by omega)) hClNa' hRkNa')
    (leTransCtx (le_impO_left a p_o) (w himpLe))
  have hKfLe := leTransCtx (closeF_rankF_le (termBelow_zero 800) (tb8 (by omega) henv) (tb8 (by omega) hpo) (tb8 (by omega) hf) (tbV (N + 4) (by omega)) (w hcl) hRkF)
    (leTransCtx (le_impO_right a p_o) (w himpLe))
  have hKmLe := maxN_le_of_le_le hMax hKaLe hKfLe
  have hRkLt := rankLt_intro (termBelow_orF (tbV (N + 1) (by omega)) (tb8 (by omega) hf)) (termBelow_succ (tbV (N + 5) (by omega))) (tb8 (by omega) hr)
    (rankF_or (tbV (N + 1) (by omega)) (tb8 (by omega) hf) (tbV (N + 3) (by omega)) (tbV (N + 4) (by omega)) (tbV (N + 5) (by omega)) hMax hRkNa' hRkF)
    (ltOfLtLe (ltRwR _ (eqSymm (w hcapEq)) (succ_lt_capOf_of_le hKmLe)) (w hcapLe))
  refine useH (rowOrdCount_mid_lt i) fun hMidLt => ?_
  have hJ1LtMid := rowOrdCount_lt_mid_of_lt (w hj1Lt)
  have hJ2LtMid := rowOrdCount_lt_mid_of_lt (w hj2Lt)
  have hNormCut := repeatOmegaO_one_normLeP_of_le (tb8 (by omega) hp) (tb8 (by omega) hctx) (tb8 (by omega) hcap)
    (termBelow_rowOrdCount (tb8 (by omega) hi)) (tb8 (by omega) hα)
    (termBelow_add (termBelow_add (tb8 (by omega) hi) (tb8 (by omega) hi)) (termBelow_num 800 1)) (tbV (N + 6) (by omega)) (tb8 (by omega) hs)
    (w hep) (w hnormα) (w hrepα) hBcut (leOfLt hMidLt)
  have hNorm1 := repeatOmegaO_one_normLeP_of_le (tb8 (by omega) hp) (tb8 (by omega) hctx) (tb8 (by omega) hcap)
    (termBelow_rowOrdCount (tb8 (by omega) hi)) (tb8 (by omega) hα)
    (termBelow_rowOrdCount (tb8 (by omega) hj1)) (tbV (N + 7) (by omega)) (tb8 (by omega) hs)
    (w hep) (w hnormα) (w hrepα) hB1 (leOfLt (ltTransCtx hJ1LtMid hMidLt))
  have hNorm2a := repeatOmegaO_one_normLeP_of_le (tb8 (by omega) hp) (tb8 (by omega) hctx) (tb8 (by omega) hcap)
    (termBelow_rowOrdCount (tb8 (by omega) hi)) (tb8 (by omega) hα)
    (termBelow_rowOrdCount (tb8 (by omega) hj2)) (tbV (N + 8) (by omega)) (tb8 (by omega) hs)
    (w hep) (w hnormα) (w hrepα) hB2a (leOfLt (ltTransCtx hJ2LtMid hMidLt))
  have hNorm2 := repeatOmegaO_one_addOne_normLeP_of_lt (tb8 (by omega) hp) (tb8 (by omega) hctx) (tb8 (by omega) hcap)
    (termBelow_rowOrdCount (tb8 (by omega) hi)) (tb8 (by omega) hα)
    (termBelow_rowOrdCount (tb8 (by omega) hj2)) (tbV (N + 8) (by omega)) (tbV (N + 9) (by omega)) (tb8 (by omega) hs)
    (w hep) (w hnormα) (w hrepα) hB2a hB2 (rowOrdCount_pos j2) (ltTransCtx hJ2LtMid hMidLt)
  have hNorm2b := normLeP_4mul_add_of_cap (tb8 (by omega) hp) (tb8 (by omega) hctx) (tb8 (by omega) hcap)
    (tbV (N + 4) (by omega)) (tbV (N + 10) (by omega)) (tb8 (by omega) hs) (w hep) (w hcapEq) hB2b hKfLe (by omega)
  have hCnf2a := repeatOmegaO_isCNF (termBelow_oneO 800) (termBelow_rowOrdCount (tb8 (by omega) hj2)) (tbV (N + 8) (by omega)) isCNF_one hB2a
  have hCnf2 := addO_isCNF (tbV (N + 8) (by omega)) (termBelow_oneO 800) (tbV (N + 9) (by omega)) hCnf2a isCNF_one hB2
  have hLt2a2 := ltO_addOneO (tbV (N + 8) (by omega)) (tbV (N + 9) (by omega)) (isCNF_to_raw (tbV (N + 8) (by omega)) hCnf2a) hB2
  let cF : Term := orF (.var (N + 1)) f
  let ncF : Term := andF (.var N) (.var (N + 2))
  let Gnc : Term := consL ncF Γ
  have hcF : TermBelow 800 cF := termBelow_orF (tbV (N + 1) (by omega)) (tb8 (by omega) hf)
  have hncF : TermBelow 800 ncF := termBelow_andF (tbV N (by omega)) (tbV (N + 2) (by omega))
  have hGnc : TermBelow 800 Gnc := termBelow_consL hncF (tb8 (by omega) hG)
  have hV1 := valid_lazy paOracle (tb8 (by omega) hp)
    (termBelow_tagLazyRow (tb8 (by omega) hj1) (tb8 (by omega) henv) (termBelow_impO (tb8 (by omega) ha) (tb8 (by omega) hpo)))
    (termBelow_consL hcF (tb8 (by omega) hG)) (tbV (N + 7) (by omega)) (tb8 (by omega) hr) (tb8 (by omega) hs)
    (repeatOmegaO_isCNF (termBelow_oneO 800) (termBelow_rowOrdCount (tb8 (by omega) hj1)) (tbV (N + 7) (by omega)) isCNF_one hB1)
    hNorm1 (paOracle_lazyLeaf_row (tb8 (by omega) hp) (tb8 (by omega) hj1) (tb8 (by omega) henv)
      (termBelow_impO (tb8 (by omega) ha) (tb8 (by omega) hpo)) hcF (termBelow_consL hcF (tb8 (by omega) hG))
      (tbV (N + 7) (by omega)) (tb8 (by omega) hr) (tb8 (by omega) hs)
      (w hctx1) (w heo) (w heb) hClImp (memL_head hcF (tb8 (by omega) hG)) hB1)
  have hV2a := valid_lazy paOracle (tb8 (by omega) hp)
    (termBelow_tagLazyRow (tb8 (by omega) hj2) (tb8 (by omega) henv) (tb8 (by omega) ha))
    (termBelow_consL (tbV N (by omega)) hGnc) (tbV (N + 8) (by omega)) (tb8 (by omega) hr) (tb8 (by omega) hs)
    hCnf2a hNorm2a (paOracle_lazyLeaf_row (tb8 (by omega) hp) (tb8 (by omega) hj2) (tb8 (by omega) henv)
      (tb8 (by omega) ha) (tbV N (by omega)) (termBelow_consL (tbV N (by omega)) hGnc)
      (tbV (N + 8) (by omega)) (tb8 (by omega) hr) (tb8 (by omega) hs)
      (w hctx2) (w heo) (w heb) hClA' (memL_head (tbV N (by omega)) hGnc) hB2a)
  have hV2b := valid_lazyId_at (tb8 (by omega) hp) (tb8 (by omega) hf) (tbV (N + 2) (by omega)) (tbV (N + 4) (by omega))
    (termBelow_consL (tbV (N + 2) (by omega)) hGnc) (tbV (N + 10) (by omega)) (tb8 (by omega) hr) (tb8 (by omega) hs)
    hNorm2b hOkF' hNegF
    (memL_tail (tb8 (by omega) hf) (tbV (N + 2) (by omega)) hGnc (memL_tail (tb8 (by omega) hf) hncF (tb8 (by omega) hG) (w hmem)))
    (memL_head (tbV (N + 2) (by omega)) hGnc) hRkF hB2b
  have hV2 := valid_and paOracle (tb8 (by omega) hp) (tbV N (by omega)) (tbV (N + 2) (by omega))
    (termBelow_tagT 7 (termBelow_tagLazyRow (tb8 (by omega) hj2) (tb8 (by omega) henv) (tb8 (by omega) ha)))
    (termBelow_tagT 7 (termBelow_tagLazyId (tb8 (by omega) hf)))
    hGnc (tbV (N + 9) (by omega)) (tbV (N + 8) (by omega)) (tbV (N + 10) (by omega)) (tb8 (by omega) hr) (tb8 (by omega) hs)
    hCnf2 hNorm2 (memL_head hncF (tb8 (by omega) hG)) (formOk_and (termBelow_nilL 800) (tbV N (by omega)) (tbV (N + 2) (by omega)) hOkA' hOkNf)
    hLt2a2
    (ltO_trans (tbV (N + 10) (by omega)) (tbV (N + 8) (by omega)) (tbV (N + 9) (by omega))
      (repeatOmegaO_zero_lt_repeatOmegaO_one (termBelow_add (termBelow_mul (termBelow_num 800 4) (tbV (N + 4) (by omega))) (termBelow_num 800 2))
        (tbV (N + 10) (by omega)) (termBelow_rowOrdCount (tb8 (by omega) hj2)) (tbV (N + 8) (by omega)) hB2b hB2a (rowOrdCount_pos j2)) hLt2a2)
    hV2a hV2b
  have hVCut := valid_cut paOracle (tb8 (by omega) hp) hcF hncF
    (termBelow_tagT 7 (termBelow_tagLazyRow (tb8 (by omega) hj1) (tb8 (by omega) henv) (termBelow_impO (tb8 (by omega) ha) (tb8 (by omega) hpo))))
    (termBelow_tagT 3 (termBelow_pair4T (tbV N (by omega)) (tbV (N + 2) (by omega))
      (termBelow_tagT 7 (termBelow_tagLazyRow (tb8 (by omega) hj2) (tb8 (by omega) henv) (tb8 (by omega) ha)))
      (termBelow_tagT 7 (termBelow_tagLazyId (tb8 (by omega) hf)))))
    (tb8 (by omega) hG) (tbV (N + 6) (by omega)) (tbV (N + 7) (by omega)) (tbV (N + 9) (by omega)) (tb8 (by omega) hr) (tb8 (by omega) hs)
    (repeatOmegaO_isCNF (termBelow_oneO 800) (termBelow_add (termBelow_add (tb8 (by omega) hi) (tb8 (by omega) hi)) (termBelow_num 800 1)) (tbV (N + 6) (by omega)) isCNF_one hBcut)
    hNormCut (formOk_or (termBelow_nilL 800) (tbV (N + 1) (by omega)) (tb8 (by omega) hf) hOkNa'' hOkF')
    (negF_or (tbV (N + 1) (by omega)) (tb8 (by omega) hf) (tbV N (by omega)) (tbV (N + 2) (by omega)) (negF_symm (tbV N (by omega)) (tbV (N + 1) (by omega)) hNegA') hNegF)
    hRkLt
    (repeatOmegaO_lt_of_lt (termBelow_oneO 800) (termBelow_rowOrdCount (tb8 (by omega) hj1))
      (termBelow_add (termBelow_add (tb8 (by omega) hi) (tb8 (by omega) hi)) (termBelow_num 800 1)) (tbV (N + 7) (by omega)) (tbV (N + 6) (by omega))
      isRawE0_one hJ1LtMid hB1 hBcut)
    (repeatOmegaO_one_addOne_lt_of_lt (termBelow_rowOrdCount (tb8 (by omega) hj2)) (tbV (N + 8) (by omega)) (tbV (N + 9) (by omega))
      (termBelow_add (termBelow_add (tb8 (by omega) hi) (tb8 (by omega) hi)) (termBelow_num 800 1)) (tbV (N + 6) (by omega))
      hB2a hB2 hBcut hJ2LtMid)
    hV1 hV2
  exact stepRes_intro paOracle (tb8 (by omega) hp)
    (termBelow_tagT 5 (termBelow_pair3T hcF
      (termBelow_tagT 7 (termBelow_tagLazyRow (tb8 (by omega) hj1) (tb8 (by omega) henv) (termBelow_impO (tb8 (by omega) ha) (tb8 (by omega) hpo))))
      (termBelow_tagT 3 (termBelow_pair4T (tbV N (by omega)) (tbV (N + 2) (by omega))
        (termBelow_tagT 7 (termBelow_tagLazyRow (tb8 (by omega) hj2) (tb8 (by omega) henv) (tb8 (by omega) ha)))
        (termBelow_tagT 7 (termBelow_tagLazyId (tb8 (by omega) hf)))))))
    (tb8 (by omega) hG) (tb8 (by omega) hα) (tbV (N + 6) (by omega)) (tb8 (by omega) hr) (tb8 (by omega) hs) (tb8 (by omega) hs)
    hVCut
    (repeatOmegaO_lt_of_lt (termBelow_oneO 800)
      (termBelow_add (termBelow_add (tb8 (by omega) hi) (tb8 (by omega) hi)) (termBelow_num 800 1))
      (termBelow_rowOrdCount (tb8 (by omega) hi)) (tbV (N + 6) (by omega)) (tb8 (by omega) hα)
      isRawE0_one hMidLt hBcut (w hrepα))
    (leRefl s) (stepBoundP_self_of_normLeP (tb8 (by omega) hp) (tb8 (by omega) hα) (tb8 (by omega) hs) (w hnormα))

/-- Case 2 (Gen): `p_o = allO x a`, `j < i`, `CtxRowCap p j a r`. -/
theorem lazyRow_case2_gen {Δ : List Form} {N : Nat}
    {p ctx cap i env p_o f Γ α r s x a j : Term}
    (hN : N + 6 ≤ 800) (hΔ : CtxFreeBelow N Δ)
    (hp : TermBelow N p) (hctx : TermBelow N ctx) (hcap : TermBelow N cap)
    (hi : TermBelow N i) (henv : TermBelow N env) (hpo : TermBelow N p_o)
    (hf : TermBelow N f) (hG : TermBelow N Γ) (hα : TermBelow N α) (hr : TermBelow N r) (hs : TermBelow N s)
    (hx : TermBelow N x) (ha : TermBelow N a) (hj : TermBelow N j)
    (hep : Prov Δ (.eq p (pairT ctx cap))) (heo : Prov Δ (EnvOk nilL env)) (heb : Prov Δ (EnvBound env s))
    (hcl : Prov Δ (CloseF .zero env p_o f)) (hmem : Prov Δ (MemL f Γ))
    (hrepα : Prov Δ (RepeatOmegaO oneO (rowOrdCount i) α)) (hnormα : Prov Δ (NormLeP p α s))
    (hpoEq : Prov Δ (.eq p_o (allO x a))) (hjLt : Prov Δ (.lt j i)) (hctxJ : Prov Δ (CtxRowCap p j a r))
    (hFA : Prov Δ (IsFormO a)) :
    Prov Δ (StepRes paOracle p Γ α r s) := by
  have hQ : AllFreeBelow N (StepRes paOracle p Γ α r s) := allFreeBelow_stepRes paOracle hp hG hα hr hs
  -- N: a', N+1: ωj, N+2: β = ωj + 1
  refine withCloseFPos (by omega) hΔ hQ (termBelow_consL (termBelow_bindVar hx) henv) ha (tb8 (by omega) hs)
    hFA (envBound_bindVar (tb8 (by omega) hx) (tb8 (by omega) henv) (tb8 (by omega) hs) heb) fun hΔ => ?_
  refine withRep1 (by omega) hΔ (allFreeBelow_mono (by omega) hQ) (termBelow_rowOrdCount (termBelow_mono (by omega) hj)) fun hΔ => ?_
  refine useH (isCNF_to_raw (tbV (N + 1) (by omega)) (repeatOmegaO_isCNF (termBelow_oneO 800) (termBelow_rowOrdCount (tb8 (by omega) hj)) (tbV (N + 1) (by omega)) isCNF_one assumeHead)) fun hRawWj => ?_
  refine withAddOne (by omega) hΔ (allFreeBelow_mono (by omega) hQ) (tbV (N + 1) (by omega)) hRawWj fun _ => ?_
  refine liftG Δ (by intro g hg; repeat (first | exact hg | apply List.mem_cons_of_mem)) fun w => ?_
  refine memG (a := CloseF .zero (consL (bindVar x) env) a (.var N)) (by simp) fun hClA' => ?_
  refine memG (a := RepeatOmegaO oneO (rowOrdCount j) (.var (N + 1))) (by simp) fun hWj => ?_
  refine memG (a := AddO (.var (N + 1)) oneO (.var (N + 2))) (by simp) fun hAdd => ?_
  have hClAll := closeF_all_pos (tb8 (by omega) henv) (tb8 (by omega) hx) (tb8 (by omega) ha) (tbV N (by omega)) hClA'
  have hFEq := closeF_unique (termBelow_zero 800) (tb8 (by omega) henv) (termBelow_allO (tb8 (by omega) hx) (tb8 (by omega) ha))
    (tb8 (by omega) hf) (termBelow_allF (tb8 (by omega) hx) (tbV N (by omega)))
    (closeF_congr (termBelow_zero 800) (tb8 (by omega) henv) (tb8 (by omega) hpo) (tb8 (by omega) hf)
      (termBelow_zero 800) (tb8 (by omega) henv) (termBelow_allO (tb8 (by omega) hx) (tb8 (by omega) ha)) (tb8 (by omega) hf)
      (eqRefl _) (eqRefl _) (w hpoEq) (eqRefl _) (w hcl)) hClAll
  have hJLtI := ltTransCtx (rowOrdCount_lt_mid_of_lt (w hjLt)) (rowOrdCount_mid_lt i)
  have hCnfβ := addO_isCNF (tbV (N + 1) (by omega)) (termBelow_oneO 800) (tbV (N + 2) (by omega))
    (repeatOmegaO_isCNF (termBelow_oneO 800) (termBelow_rowOrdCount (tb8 (by omega) hj)) (tbV (N + 1) (by omega)) isCNF_one hWj)
    isCNF_one hAdd
  have hNormβ := repeatOmegaO_one_addOne_normLeP_of_lt (tb8 (by omega) hp) (tb8 (by omega) hctx) (tb8 (by omega) hcap)
    (termBelow_rowOrdCount (tb8 (by omega) hi)) (tb8 (by omega) hα) (termBelow_rowOrdCount (tb8 (by omega) hj))
    (tbV (N + 1) (by omega)) (tbV (N + 2) (by omega)) (tb8 (by omega) hs)
    (w hep) (w hnormα) (w hrepα) hWj hAdd (rowOrdCount_pos j) hJLtI
  have hV := valid_allLeaf paOracle (tb8 (by omega) hp) (tb8 (by omega) hx) (tbV N (by omega))
    (termBelow_tagAllGen (tb8 (by omega) hj) (tb8 (by omega) henv) (tb8 (by omega) ha))
    (tb8 (by omega) hG) (tbV (N + 2) (by omega)) (tb8 (by omega) hr) (tb8 (by omega) hs)
    hCnfβ hNormβ
    (memL_congr (tb8 (by omega) hf) (tb8 (by omega) hG) (termBelow_allF (tb8 (by omega) hx) (tbV N (by omega))) (tb8 (by omega) hG)
      hFEq (eqRefl _) (w hmem))
    (closeF_formOk (termBelow_zero 800) (tb8 (by omega) henv) (termBelow_allO (tb8 (by omega) hx) (tb8 (by omega) ha))
      (termBelow_allF (tb8 (by omega) hx) (tbV N (by omega))) (termBelow_nilL 800) hClAll (w heo))
    (paOracle_allLeaf_gen (tb8 (by omega) hp) (tb8 (by omega) hj) (tb8 (by omega) henv) (tb8 (by omega) ha) (tbV (N + 1) (by omega))
      (tb8 (by omega) hx) (tbV N (by omega)) (tbV (N + 2) (by omega)) (tb8 (by omega) hr) (tb8 (by omega) hs)
      (w hctxJ) (w heo) (w heb) hClA' hWj hAdd)
  exact stepRes_intro paOracle (tb8 (by omega) hp)
    (termBelow_tagT 6 (termBelow_pair3T (tb8 (by omega) hx) (tbV N (by omega)) (termBelow_tagAllGen (tb8 (by omega) hj) (tb8 (by omega) henv) (tb8 (by omega) ha))))
    (tb8 (by omega) hG) (tb8 (by omega) hα) (tbV (N + 2) (by omega)) (tb8 (by omega) hr) (tb8 (by omega) hs) (tb8 (by omega) hs)
    hV (repeatOmegaO_one_addOne_lt_of_lt (termBelow_rowOrdCount (tb8 (by omega) hj)) (tbV (N + 1) (by omega)) (tbV (N + 2) (by omega))
      (termBelow_rowOrdCount (tb8 (by omega) hi)) (tb8 (by omega) hα) hWj hAdd (w hrepα) hJLtI)
    (leRefl s) (stepBoundP_self_of_normLeP (tb8 (by omega) hp) (tb8 (by omega) hα) (tb8 (by omega) hs) (w hnormα))

/-- Case 3 (K): `p_o = impO a (impO b a)`. -/
theorem lazyRow_case3_k {Δ : List Form} {N : Nat}
    {p ctx cap rb i env p_o f Γ α r s a b : Term}
    (hN : N + 10 ≤ 800) (hΔ : CtxFreeBelow N Δ)
    (hp : TermBelow N p) (hctx : TermBelow N ctx) (hcap : TermBelow N cap)
    (hi : TermBelow N i) (henv : TermBelow N env) (hpo : TermBelow N p_o)
    (hf : TermBelow N f) (hG : TermBelow N Γ) (hα : TermBelow N α) (hr : TermBelow N r) (hs : TermBelow N s)
    (ha : TermBelow N a) (hb : TermBelow N b)
    (hep : Prov Δ (.eq p (pairT ctx cap))) (hcapEq : Prov Δ (.eq cap (capOf rb))) (hpoLe : Prov Δ (.le p_o rb))
    (heo : Prov Δ (EnvOk nilL env)) (heb : Prov Δ (EnvBound env s))
    (hcl : Prov Δ (CloseF .zero env p_o f)) (hmem : Prov Δ (MemL f Γ))
    (hrepα : Prov Δ (RepeatOmegaO oneO (rowOrdCount i) α)) (hnormα : Prov Δ (NormLeP p α s))
    (hpoEq : Prov Δ (.eq p_o (impO a (impO b a)))) (hFA : Prov Δ (IsFormO a)) (hFB : Prov Δ (IsFormO b)) :
    Prov Δ (StepRes paOracle p Γ α r s) := by
  have hQ : AllFreeBelow N (StepRes paOracle p Γ α r s) := allFreeBelow_stepRes paOracle hp hG hα hr hs
  -- N: a', N+1: na, N+2: nb, N+3: k, N+4: 4k+2, N+5: 4k+4, N+6: 4k+6, N+7: 4k+8
  refine withCloseFPos (by omega) hΔ hQ henv ha (tb8 (by omega) hs) hFA heb fun hΔ => ?_
  refine withCloseFNeg (by omega) hΔ (allFreeBelow_mono (by omega) hQ) (termBelow_mono (by omega) henv) (termBelow_mono (by omega) ha)
    (tb8 (by omega) hs) (weakHead hFA) (weakHead heb) fun hΔ => ?_
  refine withCloseFNeg (by omega) hΔ (allFreeBelow_mono (by omega) hQ) (termBelow_mono (by omega) henv) (termBelow_mono (by omega) hb)
    (tb8 (by omega) hs) (weakHead (weakHead hFB)) (weakHead (weakHead heb)) fun hΔ => ?_
  refine useH (closeF_formOk (termBelow_zero 800) (tb8 (by omega) henv) (tb8 (by omega) ha) (tbV N (by omega)) (termBelow_nilL 800)
      (weakHead (weakHead assumeHead)) (weakHead (weakHead (weakHead heo)))) fun hOkA' => ?_
  refine withRankF (by omega) hΔ (allFreeBelow_mono (by omega) hQ) (termBelow_nilL 800) (tbV N (by omega)) hOkA' fun hΔ => ?_
  refine withRep0 (by omega) hΔ (allFreeBelow_mono (by omega) hQ) (termBelow_add (termBelow_mul (termBelow_num _ 4) (tbV (N + 3) (by omega))) (termBelow_num _ 2)) fun hΔ => ?_
  refine withRep0 (by omega) hΔ (allFreeBelow_mono (by omega) hQ) (termBelow_add (termBelow_mul (termBelow_num _ 4) (tbV (N + 3) (by omega))) (termBelow_num _ 4)) fun hΔ => ?_
  refine withRep0 (by omega) hΔ (allFreeBelow_mono (by omega) hQ) (termBelow_add (termBelow_mul (termBelow_num _ 4) (tbV (N + 3) (by omega))) (termBelow_num _ 6)) fun hΔ => ?_
  refine withRep0 (by omega) hΔ (allFreeBelow_mono (by omega) hQ) (termBelow_add (termBelow_mul (termBelow_num _ 4) (tbV (N + 3) (by omega))) (termBelow_num _ 8)) fun _ => ?_
  refine liftG Δ (by intro g hg; repeat (first | exact hg | apply List.mem_cons_of_mem)) fun w => ?_
  refine memG (a := CloseF .zero env a (.var N)) (by simp) fun hClA' => ?_
  refine memG (a := CloseF (.succ .zero) env a (.var (N + 1))) (by simp) fun hClNa => ?_
  refine memG (a := CloseF (.succ .zero) env b (.var (N + 2))) (by simp) fun hClNb => ?_
  refine memG (a := RankF (.var N) (.var (N + 3))) (by simp) fun hRk => ?_
  refine memG (a := RepeatOmegaO zeroO (.add (.mul (.num 4) (.var (N + 3))) (.num 2)) (.var (N + 4))) (by simp) fun hB0 => ?_
  refine memG (a := RepeatOmegaO zeroO (.add (.mul (.num 4) (.var (N + 3))) (.num 4)) (.var (N + 5))) (by simp) fun hB1 => ?_
  refine memG (a := RepeatOmegaO zeroO (.add (.mul (.num 4) (.var (N + 3))) (.num 6)) (.var (N + 6))) (by simp) fun hB2 => ?_
  refine memG (a := RepeatOmegaO zeroO (.add (.mul (.num 4) (.var (N + 3))) (.num 8)) (.var (N + 7))) (by simp) fun hB3 => ?_
  let fInner : Term := orF (.var (N + 2)) (.var N)
  let fExp : Term := orF (.var (N + 1)) fInner
  have hfIn : TermBelow 800 fInner := termBelow_orF (tbV (N + 2) (by omega)) (tbV N (by omega))
  have hfExp : TermBelow 800 fExp := termBelow_orF (tbV (N + 1) (by omega)) hfIn
  have hClExp := closeF_imp_pos (tb8 (by omega) henv) (tb8 (by omega) ha) (termBelow_impO (tb8 (by omega) hb) (tb8 (by omega) ha))
    (tbV (N + 1) (by omega)) hfIn hClNa
    (closeF_imp_pos (tb8 (by omega) henv) (tb8 (by omega) hb) (tb8 (by omega) ha) (tbV (N + 2) (by omega)) (tbV N (by omega)) hClNb hClA')
  have hFEq := closeF_unique (termBelow_zero 800) (tb8 (by omega) henv) (termBelow_impO (tb8 (by omega) ha) (termBelow_impO (tb8 (by omega) hb) (tb8 (by omega) ha)))
    (tb8 (by omega) hf) hfExp
    (closeF_congr (termBelow_zero 800) (tb8 (by omega) henv) (tb8 (by omega) hpo) (tb8 (by omega) hf)
      (termBelow_zero 800) (tb8 (by omega) henv) (termBelow_impO (tb8 (by omega) ha) (termBelow_impO (tb8 (by omega) hb) (tb8 (by omega) ha))) (tb8 (by omega) hf)
      (eqRefl _) (eqRefl _) (w hpoEq) (eqRefl _) (w hcl)) hClExp
  have hMemExp := memL_congr (tb8 (by omega) hf) (tb8 (by omega) hG) hfExp (tb8 (by omega) hG) hFEq (eqRefl _) (w hmem)
  have hOkA := closeF_formOk (termBelow_zero 800) (tb8 (by omega) henv) (tb8 (by omega) ha) (tbV N (by omega)) (termBelow_nilL 800) hClA' (w heo)
  have hOkNa := closeF_formOk (termBelow_num 800 1) (tb8 (by omega) henv) (tb8 (by omega) ha) (tbV (N + 1) (by omega)) (termBelow_nilL 800) hClNa (w heo)
  have hOkNb := closeF_formOk (termBelow_num 800 1) (tb8 (by omega) henv) (tb8 (by omega) hb) (tbV (N + 2) (by omega)) (termBelow_nilL 800) hClNb (w heo)
  have hOkIn := formOk_or (termBelow_nilL 800) (tbV (N + 2) (by omega)) (tbV N (by omega)) hOkNb hOkA
  have hOkExp := formOk_or (termBelow_nilL 800) (tbV (N + 1) (by omega)) hfIn hOkNa hOkIn
  have hKLe := leTransCtx (closeF_rankF_le (termBelow_zero 800) (tb8 (by omega) henv) (tb8 (by omega) ha) (tbV N (by omega)) (tbV (N + 3) (by omega)) hClA' hRk)
    (leTransCtx (leRwR _ (eqSymm (w hpoEq)) (le_impO_left a (impO b a))) (w hpoLe))
  let G1 := consL (.var (N + 1)) Γ; let G2 := consL fInner G1; let G3 := consL (.var N) G2
  have hG1 : TermBelow 800 G1 := termBelow_consL (tbV (N + 1) (by omega)) (tb8 (by omega) hG)
  have hG2 : TermBelow 800 G2 := termBelow_consL hfIn hG1
  have hG3 : TermBelow 800 G3 := termBelow_consL (tbV N (by omega)) hG2
  have hV0 := valid_lazyId_at (tb8 (by omega) hp) (tbV N (by omega)) (tbV (N + 1) (by omega)) (tbV (N + 3) (by omega)) hG3 (tbV (N + 4) (by omega)) (tb8 (by omega) hr) (tb8 (by omega) hs)
    (normLeP_4mul_add_of_cap (tb8 (by omega) hp) (tb8 (by omega) hctx) (tb8 (by omega) hcap) (tbV (N + 3) (by omega)) (tbV (N + 4) (by omega)) (tb8 (by omega) hs)
      (w hep) (w hcapEq) hB0 hKLe (by omega))
    hOkA (negF_closeF (tb8 (by omega) henv) (tb8 (by omega) ha) (tbV N (by omega)) (tbV (N + 1) (by omega)) hClA' hClNa)
    (memL_head (tbV N (by omega)) hG2) (memL_tail (tbV (N + 1) (by omega)) (tbV N (by omega)) hG2 (memL_tail (tbV (N + 1) (by omega)) hfIn hG1 (memL_head (tbV (N + 1) (by omega)) (tb8 (by omega) hG))))
    hRk hB0
  have hV1 := valid_or2_4mul (tb8 (by omega) hp) (tb8 (by omega) hctx) (tb8 (by omega) hcap) (tbV (N + 2) (by omega)) (tbV N (by omega))
    (termBelow_tagT 7 (termBelow_tagLazyId (tbV N (by omega)))) hG2 (tbV (N + 3) (by omega)) (tbV (N + 4) (by omega)) (tbV (N + 5) (by omega)) (tb8 (by omega) hr) (tb8 (by omega) hs)
    (w hep) (w hcapEq) hKLe (by omega) (by omega) hB0 hB1 (memL_head hfIn hG1) hOkIn hV0
  have hV2 := valid_or2_4mul (tb8 (by omega) hp) (tb8 (by omega) hctx) (tb8 (by omega) hcap) (tbV (N + 1) (by omega)) hfIn
    (termBelow_tagT 2 (termBelow_pair3T (tbV (N + 2) (by omega)) (tbV N (by omega)) (termBelow_tagT 7 (termBelow_tagLazyId (tbV N (by omega))))))
    hG1 (tbV (N + 3) (by omega)) (tbV (N + 5) (by omega)) (tbV (N + 6) (by omega)) (tb8 (by omega) hr) (tb8 (by omega) hs)
    (w hep) (w hcapEq) hKLe (by omega) (by omega) hB1 hB2 (memL_tail hfExp (tbV (N + 1) (by omega)) (tb8 (by omega) hG) hMemExp) hOkExp hV1
  have hV3 := valid_or1_4mul (tb8 (by omega) hp) (tb8 (by omega) hctx) (tb8 (by omega) hcap) (tbV (N + 1) (by omega)) hfIn
    (termBelow_tagT 2 (termBelow_pair3T (tbV (N + 1) (by omega)) hfIn
      (termBelow_tagT 2 (termBelow_pair3T (tbV (N + 2) (by omega)) (tbV N (by omega)) (termBelow_tagT 7 (termBelow_tagLazyId (tbV N (by omega))))))))
    (tb8 (by omega) hG) (tbV (N + 3) (by omega)) (tbV (N + 6) (by omega)) (tbV (N + 7) (by omega)) (tb8 (by omega) hr) (tb8 (by omega) hs)
    (w hep) (w hcapEq) hKLe (by omega) (by omega) hB2 hB3 hMemExp hOkExp hV2
  exact stepRes_of_finite (tb8 (by omega) hp)
    (termBelow_tagT 1 (termBelow_pair3T (tbV (N + 1) (by omega)) hfIn
      (termBelow_tagT 2 (termBelow_pair3T (tbV (N + 1) (by omega)) hfIn
        (termBelow_tagT 2 (termBelow_pair3T (tbV (N + 2) (by omega)) (tbV N (by omega)) (termBelow_tagT 7 (termBelow_tagLazyId (tbV N (by omega))))))))))
    (tb8 (by omega) hG) (termBelow_add (termBelow_mul (termBelow_num 800 4) (tbV (N + 3) (by omega))) (termBelow_num 800 8))
    (tbV (N + 7) (by omega)) (tb8 (by omega) hi) (tb8 (by omega) hα) (tb8 (by omega) hr) (tb8 (by omega) hs)
    hV3 hB3 (w hrepα) (w hnormα)

/-- Case 4 (S): `p_o = impO (impO a (impO b c)) (impO (impO a b) (impO a c))`. -/
theorem lazyRow_case4_s {Δ : List Form} {N : Nat}
    {p ctx cap rb i env p_o f Γ α r s a b c : Term}
    (hN : N + 26 ≤ 800) (hΔ : CtxFreeBelow N Δ)
    (hp : TermBelow N p) (hctx : TermBelow N ctx) (hcap : TermBelow N cap)
    (hi : TermBelow N i) (henv : TermBelow N env) (hpo : TermBelow N p_o)
    (hf : TermBelow N f) (hG : TermBelow N Γ) (hα : TermBelow N α) (hr : TermBelow N r) (hs : TermBelow N s)
    (ha : TermBelow N a) (hb : TermBelow N b) (hc : TermBelow N c)
    (hep : Prov Δ (.eq p (pairT ctx cap))) (hcapEq : Prov Δ (.eq cap (capOf rb))) (hpoLe : Prov Δ (.le p_o rb))
    (heo : Prov Δ (EnvOk nilL env)) (heb : Prov Δ (EnvBound env s))
    (hcl : Prov Δ (CloseF .zero env p_o f)) (hmem : Prov Δ (MemL f Γ))
    (hrepα : Prov Δ (RepeatOmegaO oneO (rowOrdCount i) α)) (hnormα : Prov Δ (NormLeP p α s))
    (hpoEq : Prov Δ (.eq p_o (impO (impO a (impO b c)) (impO (impO a b) (impO a c)))))
    (hFA : Prov Δ (IsFormO a)) (hFB : Prov Δ (IsFormO b)) (hFC : Prov Δ (IsFormO c)) :
    Prov Δ (StepRes paOracle p Γ α r s) := by
  have hQ : AllFreeBelow N (StepRes paOracle p Γ α r s) := allFreeBelow_stepRes paOracle hp hG hα hr hs
  -- N..N+5: a', na, b', nb, c', nc
  refine withCloseFPos (by omega) hΔ hQ henv ha (tb8 (by omega) hs) hFA heb fun hΔ => ?_
  refine withCloseFNeg (by omega) hΔ (allFreeBelow_mono (by omega) hQ) (termBelow_mono (by omega) henv) (termBelow_mono (by omega) ha) (tb8 (by omega) hs) (weakHead hFA) (weakHead heb) fun hΔ => ?_
  refine withCloseFPos (by omega) hΔ (allFreeBelow_mono (by omega) hQ) (termBelow_mono (by omega) henv) (termBelow_mono (by omega) hb) (tb8 (by omega) hs) (weakHead (weakHead hFB)) (weakHead (weakHead heb)) fun hΔ => ?_
  refine withCloseFNeg (by omega) hΔ (allFreeBelow_mono (by omega) hQ) (termBelow_mono (by omega) henv) (termBelow_mono (by omega) hb) (tb8 (by omega) hs) (weakHead (weakHead (weakHead hFB))) (weakHead (weakHead (weakHead heb))) fun hΔ => ?_
  refine withCloseFPos (by omega) hΔ (allFreeBelow_mono (by omega) hQ) (termBelow_mono (by omega) henv) (termBelow_mono (by omega) hc) (tb8 (by omega) hs) (weakHead (weakHead (weakHead (weakHead hFC)))) (weakHead (weakHead (weakHead (weakHead heb)))) fun hΔ => ?_
  refine withCloseFNeg (by omega) hΔ (allFreeBelow_mono (by omega) hQ) (termBelow_mono (by omega) henv) (termBelow_mono (by omega) hc) (tb8 (by omega) hs) (weakHead (weakHead (weakHead (weakHead (weakHead hFC))))) (weakHead (weakHead (weakHead (weakHead (weakHead heb))))) fun hΔ => ?_
  -- N+6: ka, N+7: kb, N+8: kc, N+9: mab, N+10: m
  refine liftG Δ (by intro g hg; repeat (first | exact hg | apply List.mem_cons_of_mem)) fun w6 => ?_
  refine useH (closeF_formOk (termBelow_zero 800) (tb8 (by omega) henv) (tb8 (by omega) ha) (tbV N (by omega)) (termBelow_nilL 800) (assume (by simp)) (w6 heo)) fun hOkA6 => ?_
  refine useH (closeF_formOk (termBelow_zero 800) (tb8 (by omega) henv) (tb8 (by omega) hb) (tbV (N + 2) (by omega)) (termBelow_nilL 800) (assume (by simp)) (w6 heo)) fun hOkB6 => ?_
  refine useH (closeF_formOk (termBelow_zero 800) (tb8 (by omega) henv) (tb8 (by omega) hc) (tbV (N + 4) (by omega)) (termBelow_nilL 800) (assume (by simp)) (w6 heo)) fun hOkC6 => ?_
  refine withRankF (by omega) hΔ (allFreeBelow_mono (by omega) hQ) (termBelow_nilL 800) (tbV N (by omega)) hOkA6 fun hΔ => ?_
  refine withRankF (by omega) hΔ (allFreeBelow_mono (by omega) hQ) (termBelow_nilL 800) (tbV (N + 2) (by omega)) (weakHead hOkB6) fun hΔ => ?_
  refine withRankF (by omega) hΔ (allFreeBelow_mono (by omega) hQ) (termBelow_nilL 800) (tbV (N + 4) (by omega)) (weakHead (weakHead hOkC6)) fun hΔ => ?_
  refine withMaxN (by omega) hΔ (allFreeBelow_mono (by omega) hQ) (tbV (N + 6) (by omega)) (tbV (N + 7) (by omega)) fun hΔ => ?_
  refine withMaxN (by omega) hΔ (allFreeBelow_mono (by omega) hQ) (tbV (N + 9) (by omega)) (tbV (N + 8) (by omega)) fun hΔ => ?_
  -- N+11: 4ka+2, N+12: 4kb+2, N+13: 4kc+2, N+14..N+22: 4m+3,4,5,7,9,11,13,15,17
  refine withRep0 (by omega) hΔ (allFreeBelow_mono (by omega) hQ) (termBelow_add (termBelow_mul (termBelow_num _ 4) (tbV (N + 6) (by omega))) (termBelow_num _ 2)) fun hΔ => ?_
  refine withRep0 (by omega) hΔ (allFreeBelow_mono (by omega) hQ) (termBelow_add (termBelow_mul (termBelow_num _ 4) (tbV (N + 7) (by omega))) (termBelow_num _ 2)) fun hΔ => ?_
  refine withRep0 (by omega) hΔ (allFreeBelow_mono (by omega) hQ) (termBelow_add (termBelow_mul (termBelow_num _ 4) (tbV (N + 8) (by omega))) (termBelow_num _ 2)) fun hΔ => ?_
  refine withRep0 (by omega) hΔ (allFreeBelow_mono (by omega) hQ) (termBelow_add (termBelow_mul (termBelow_num _ 4) (tbV (N + 10) (by omega))) (termBelow_num _ 3)) fun hΔ => ?_
  refine withRep0 (by omega) hΔ (allFreeBelow_mono (by omega) hQ) (termBelow_add (termBelow_mul (termBelow_num _ 4) (tbV (N + 10) (by omega))) (termBelow_num _ 4)) fun hΔ => ?_
  refine withRep0 (by omega) hΔ (allFreeBelow_mono (by omega) hQ) (termBelow_add (termBelow_mul (termBelow_num _ 4) (tbV (N + 10) (by omega))) (termBelow_num _ 5)) fun hΔ => ?_
  refine withRep0 (by omega) hΔ (allFreeBelow_mono (by omega) hQ) (termBelow_add (termBelow_mul (termBelow_num _ 4) (tbV (N + 10) (by omega))) (termBelow_num _ 7)) fun hΔ => ?_
  refine withRep0 (by omega) hΔ (allFreeBelow_mono (by omega) hQ) (termBelow_add (termBelow_mul (termBelow_num _ 4) (tbV (N + 10) (by omega))) (termBelow_num _ 9)) fun hΔ => ?_
  refine withRep0 (by omega) hΔ (allFreeBelow_mono (by omega) hQ) (termBelow_add (termBelow_mul (termBelow_num _ 4) (tbV (N + 10) (by omega))) (termBelow_num _ 11)) fun hΔ => ?_
  refine withRep0 (by omega) hΔ (allFreeBelow_mono (by omega) hQ) (termBelow_add (termBelow_mul (termBelow_num _ 4) (tbV (N + 10) (by omega))) (termBelow_num _ 13)) fun hΔ => ?_
  refine withRep0 (by omega) hΔ (allFreeBelow_mono (by omega) hQ) (termBelow_add (termBelow_mul (termBelow_num _ 4) (tbV (N + 10) (by omega))) (termBelow_num _ 15)) fun hΔ => ?_
  refine withRep0 (by omega) hΔ (allFreeBelow_mono (by omega) hQ) (termBelow_add (termBelow_mul (termBelow_num _ 4) (tbV (N + 10) (by omega))) (termBelow_num _ 17)) fun _ => ?_
  refine liftG Δ (by intro g hg; repeat (first | exact hg | apply List.mem_cons_of_mem)) fun w => ?_
  refine memG (a := CloseF .zero env a (.var N)) (by simp) fun hClA' => ?_
  refine memG (a := CloseF (.succ .zero) env a (.var (N + 1))) (by simp) fun hClNa => ?_
  refine memG (a := CloseF .zero env b (.var (N + 2))) (by simp) fun hClB' => ?_
  refine memG (a := CloseF (.succ .zero) env b (.var (N + 3))) (by simp) fun hClNb => ?_
  refine memG (a := CloseF .zero env c (.var (N + 4))) (by simp) fun hClC' => ?_
  refine memG (a := CloseF (.succ .zero) env c (.var (N + 5))) (by simp) fun hClNc => ?_
  refine memG (a := RankF (.var N) (.var (N + 6))) (by simp) fun hRkA => ?_
  refine memG (a := RankF (.var (N + 2)) (.var (N + 7))) (by simp) fun hRkB => ?_
  refine memG (a := RankF (.var (N + 4)) (.var (N + 8))) (by simp) fun hRkC => ?_
  refine memG (a := MaxN (.var (N + 6)) (.var (N + 7)) (.var (N + 9))) (by simp) fun hMab => ?_
  refine memG (a := MaxN (.var (N + 9)) (.var (N + 8)) (.var (N + 10))) (by simp) fun hM => ?_
  refine memG (a := RepeatOmegaO zeroO (.add (.mul (.num 4) (.var (N + 6))) (.num 2)) (.var (N + 11))) (by simp) fun hBa => ?_
  refine memG (a := RepeatOmegaO zeroO (.add (.mul (.num 4) (.var (N + 7))) (.num 2)) (.var (N + 12))) (by simp) fun hBb => ?_
  refine memG (a := RepeatOmegaO zeroO (.add (.mul (.num 4) (.var (N + 8))) (.num 2)) (.var (N + 13))) (by simp) fun hBc => ?_
  refine memG (a := RepeatOmegaO zeroO (.add (.mul (.num 4) (.var (N + 10))) (.num 3)) (.var (N + 14))) (by simp) fun hB3 => ?_
  refine memG (a := RepeatOmegaO zeroO (.add (.mul (.num 4) (.var (N + 10))) (.num 4)) (.var (N + 15))) (by simp) fun hB4 => ?_
  refine memG (a := RepeatOmegaO zeroO (.add (.mul (.num 4) (.var (N + 10))) (.num 5)) (.var (N + 16))) (by simp) fun hB5 => ?_
  refine memG (a := RepeatOmegaO zeroO (.add (.mul (.num 4) (.var (N + 10))) (.num 7)) (.var (N + 17))) (by simp) fun hB7 => ?_
  refine memG (a := RepeatOmegaO zeroO (.add (.mul (.num 4) (.var (N + 10))) (.num 9)) (.var (N + 18))) (by simp) fun hB9 => ?_
  refine memG (a := RepeatOmegaO zeroO (.add (.mul (.num 4) (.var (N + 10))) (.num 11)) (.var (N + 19))) (by simp) fun hB11 => ?_
  refine memG (a := RepeatOmegaO zeroO (.add (.mul (.num 4) (.var (N + 10))) (.num 13)) (.var (N + 20))) (by simp) fun hB13 => ?_
  refine memG (a := RepeatOmegaO zeroO (.add (.mul (.num 4) (.var (N + 10))) (.num 15)) (.var (N + 21))) (by simp) fun hB15 => ?_
  refine memG (a := RepeatOmegaO zeroO (.add (.mul (.num 4) (.var (N + 10))) (.num 17)) (.var (N + 22))) (by simp) fun hB17 => ?_
  let Dbc := andF (.var (N + 2)) (.var (N + 5))
  let D1 := andF (.var N) Dbc
  let D2 := andF (.var N) (.var (N + 3))
  let D3 := orF (.var (N + 1)) (.var (N + 4))
  let R1 := orF D2 D3
  let fExp := orF D1 R1
  have hDbc : TermBelow 800 Dbc := termBelow_andF (tbV (N + 2) (by omega)) (tbV (N + 5) (by omega))
  have hD1 : TermBelow 800 D1 := termBelow_andF (tbV N (by omega)) hDbc
  have hD2 : TermBelow 800 D2 := termBelow_andF (tbV N (by omega)) (tbV (N + 3) (by omega))
  have hD3 : TermBelow 800 D3 := termBelow_orF (tbV (N + 1) (by omega)) (tbV (N + 4) (by omega))
  have hR1 : TermBelow 800 R1 := termBelow_orF hD2 hD3
  have hfExp : TermBelow 800 fExp := termBelow_orF hD1 hR1
  have hClExp := closeF_imp_pos (tb8 (by omega) henv)
    (termBelow_impO (tb8 (by omega) ha) (termBelow_impO (tb8 (by omega) hb) (tb8 (by omega) hc)))
    (termBelow_impO (termBelow_impO (tb8 (by omega) ha) (tb8 (by omega) hb)) (termBelow_impO (tb8 (by omega) ha) (tb8 (by omega) hc)))
    hD1 hR1
    (closeF_imp_neg (tb8 (by omega) henv) (tb8 (by omega) ha) (termBelow_impO (tb8 (by omega) hb) (tb8 (by omega) hc)) (tbV N (by omega)) hDbc
      hClA' (closeF_imp_neg (tb8 (by omega) henv) (tb8 (by omega) hb) (tb8 (by omega) hc) (tbV (N + 2) (by omega)) (tbV (N + 5) (by omega)) hClB' hClNc))
    (closeF_imp_pos (tb8 (by omega) henv) (termBelow_impO (tb8 (by omega) ha) (tb8 (by omega) hb)) (termBelow_impO (tb8 (by omega) ha) (tb8 (by omega) hc)) hD2 hD3
      (closeF_imp_neg (tb8 (by omega) henv) (tb8 (by omega) ha) (tb8 (by omega) hb) (tbV N (by omega)) (tbV (N + 3) (by omega)) hClA' hClNb)
      (closeF_imp_pos (tb8 (by omega) henv) (tb8 (by omega) ha) (tb8 (by omega) hc) (tbV (N + 1) (by omega)) (tbV (N + 4) (by omega)) hClNa hClC'))
  have hFEq := closeF_unique (termBelow_zero 800) (tb8 (by omega) henv)
    (termBelow_impO (termBelow_impO (tb8 (by omega) ha) (termBelow_impO (tb8 (by omega) hb) (tb8 (by omega) hc)))
      (termBelow_impO (termBelow_impO (tb8 (by omega) ha) (tb8 (by omega) hb)) (termBelow_impO (tb8 (by omega) ha) (tb8 (by omega) hc))))
    (tb8 (by omega) hf) hfExp
    (closeF_congr (termBelow_zero 800) (tb8 (by omega) henv) (tb8 (by omega) hpo) (tb8 (by omega) hf)
      (termBelow_zero 800) (tb8 (by omega) henv)
      (termBelow_impO (termBelow_impO (tb8 (by omega) ha) (termBelow_impO (tb8 (by omega) hb) (tb8 (by omega) hc)))
        (termBelow_impO (termBelow_impO (tb8 (by omega) ha) (tb8 (by omega) hb)) (termBelow_impO (tb8 (by omega) ha) (tb8 (by omega) hc))))
      (tb8 (by omega) hf) (eqRefl _) (eqRefl _) (w hpoEq) (eqRefl _) (w hcl)) hClExp
  have hMemExp := memL_congr (tb8 (by omega) hf) (tb8 (by omega) hG) hfExp (tb8 (by omega) hG) hFEq (eqRefl _) (w hmem)
  have hOkA := closeF_formOk (termBelow_zero 800) (tb8 (by omega) henv) (tb8 (by omega) ha) (tbV N (by omega)) (termBelow_nilL 800) hClA' (w heo)
  have hOkNa := closeF_formOk (termBelow_num 800 1) (tb8 (by omega) henv) (tb8 (by omega) ha) (tbV (N + 1) (by omega)) (termBelow_nilL 800) hClNa (w heo)
  have hOkB := closeF_formOk (termBelow_zero 800) (tb8 (by omega) henv) (tb8 (by omega) hb) (tbV (N + 2) (by omega)) (termBelow_nilL 800) hClB' (w heo)
  have hOkNb := closeF_formOk (termBelow_num 800 1) (tb8 (by omega) henv) (tb8 (by omega) hb) (tbV (N + 3) (by omega)) (termBelow_nilL 800) hClNb (w heo)
  have hOkC := closeF_formOk (termBelow_zero 800) (tb8 (by omega) henv) (tb8 (by omega) hc) (tbV (N + 4) (by omega)) (termBelow_nilL 800) hClC' (w heo)
  have hOkNc := closeF_formOk (termBelow_num 800 1) (tb8 (by omega) henv) (tb8 (by omega) hc) (tbV (N + 5) (by omega)) (termBelow_nilL 800) hClNc (w heo)
  have hOkDbc := formOk_and (termBelow_nilL 800) (tbV (N + 2) (by omega)) (tbV (N + 5) (by omega)) hOkB hOkNc
  have hOkD1 := formOk_and (termBelow_nilL 800) (tbV N (by omega)) hDbc hOkA hOkDbc
  have hOkD2 := formOk_and (termBelow_nilL 800) (tbV N (by omega)) (tbV (N + 3) (by omega)) hOkA hOkNb
  have hOkD3 := formOk_or (termBelow_nilL 800) (tbV (N + 1) (by omega)) (tbV (N + 4) (by omega)) hOkNa hOkC
  have hOkR1 := formOk_or (termBelow_nilL 800) hD2 hD3 hOkD2 hOkD3
  have hOkExp := formOk_or (termBelow_nilL 800) hD1 hR1 hOkD1 hOkR1
  have hNegA := negF_closeF (tb8 (by omega) henv) (tb8 (by omega) ha) (tbV N (by omega)) (tbV (N + 1) (by omega)) hClA' hClNa
  have hNegB := negF_closeF (tb8 (by omega) henv) (tb8 (by omega) hb) (tbV (N + 2) (by omega)) (tbV (N + 3) (by omega)) hClB' hClNb
  have hNegC := negF_closeF (tb8 (by omega) henv) (tb8 (by omega) hc) (tbV (N + 4) (by omega)) (tbV (N + 5) (by omega)) hClC' hClNc
  have hL1 := leTransCtx (leRwR _ (eqSymm (w hpoEq)) (le_impO_left _ _)) (w hpoLe)
  have hKaLe := leTransCtx (closeF_rankF_le (termBelow_zero 800) (tb8 (by omega) henv) (tb8 (by omega) ha) (tbV N (by omega)) (tbV (N + 6) (by omega)) hClA' hRkA) (leTransCtx (le_impO_left _ _) hL1)
  have hKbLe := leTransCtx (closeF_rankF_le (termBelow_zero 800) (tb8 (by omega) henv) (tb8 (by omega) hb) (tbV (N + 2) (by omega)) (tbV (N + 7) (by omega)) hClB' hRkB) (leTransCtx (le_impO_left _ _) (leTransCtx (le_impO_right _ _) hL1))
  have hKcLe := leTransCtx (closeF_rankF_le (termBelow_zero 800) (tb8 (by omega) henv) (tb8 (by omega) hc) (tbV (N + 4) (by omega)) (tbV (N + 8) (by omega)) hClC' hRkC) (leTransCtx (le_impO_right _ _) (leTransCtx (le_impO_right _ _) hL1))
  have hMLe := maxN_le_of_le_le hM (maxN_le_of_le_le hMab hKaLe hKbLe) hKcLe
  have hKaLeM := leTransCtx (maxN_le_left hMab) (maxN_le_left hM)
  have hKbLeM := leTransCtx (maxN_le_right hMab) (maxN_le_left hM)
  have hKcLeM := maxN_le_right hM
  let G1 := consL D1 Γ; let G2 := consL R1 G1; let G3 := consL D2 G2
  let G4 := consL D3 G3; let G5 := consL (.var (N + 1)) G4; let G6 := consL (.var (N + 4)) G5
  let G7 := consL Dbc G6; let G8 := consL (.var (N + 2)) G7
  have hG1 : TermBelow 800 G1 := termBelow_consL hD1 (tb8 (by omega) hG)
  have hG2 : TermBelow 800 G2 := termBelow_consL hR1 hG1
  have hG3 : TermBelow 800 G3 := termBelow_consL hD2 hG2
  have hG4 : TermBelow 800 G4 := termBelow_consL hD3 hG3
  have hG5 : TermBelow 800 G5 := termBelow_consL (tbV (N + 1) (by omega)) hG4
  have hG6 : TermBelow 800 G6 := termBelow_consL (tbV (N + 4) (by omega)) hG5
  have hG7 : TermBelow 800 G7 := termBelow_consL hDbc hG6
  have hG8 : TermBelow 800 G8 := termBelow_consL (tbV (N + 2) (by omega)) hG7
  refine useH (memL_tail (tbV (N + 1) (by omega)) (tbV (N + 4) (by omega)) hG5 (memL_head (tbV (N + 1) (by omega)) hG4)) fun hNaG6 => ?_
  refine useH (memL_tail hD2 (tbV (N + 4) (by omega)) hG5 (memL_tail hD2 (tbV (N + 1) (by omega)) hG4 (memL_tail hD2 hD3 hG3 (memL_head hD2 hG2)))) fun hD2G6 => ?_
  refine useH (memL_tail hD1 (tbV (N + 4) (by omega)) hG5 (memL_tail hD1 (tbV (N + 1) (by omega)) hG4 (memL_tail hD1 hD3 hG3 (memL_tail hD1 hD2 hG2 (memL_tail hD1 hR1 hG1 (memL_head hD1 (tb8 (by omega) hG))))))) fun hD1G6 => ?_
  have hNormA := normLeP_4mul_add_of_cap (tb8 (by omega) hp) (tb8 (by omega) hctx) (tb8 (by omega) hcap) (tbV (N + 6) (by omega)) (tbV (N + 11) (by omega)) (tb8 (by omega) hs) (w hep) (w hcapEq) hBa hKaLe (by omega)
  have hNormB := normLeP_4mul_add_of_cap (tb8 (by omega) hp) (tb8 (by omega) hctx) (tb8 (by omega) hcap) (tbV (N + 7) (by omega)) (tbV (N + 12) (by omega)) (tb8 (by omega) hs) (w hep) (w hcapEq) hBb hKbLe (by omega)
  have hNormC := normLeP_4mul_add_of_cap (tb8 (by omega) hp) (tb8 (by omega) hctx) (tb8 (by omega) hcap) (tbV (N + 8) (by omega)) (tbV (N + 13) (by omega)) (tb8 (by omega) hs) (w hep) (w hcapEq) hBc hKcLe (by omega)
  have hVA8 := valid_lazyId_at (tb8 (by omega) hp) (tbV N (by omega)) (tbV (N + 1) (by omega)) (tbV (N + 6) (by omega)) (termBelow_consL (tbV N (by omega)) hG8) (tbV (N + 11) (by omega)) (tb8 (by omega) hr) (tb8 (by omega) hs)
    hNormA hOkA hNegA (memL_head (tbV N (by omega)) hG8) (memL_tail (tbV (N + 1) (by omega)) (tbV N (by omega)) hG8 (memL_tail (tbV (N + 1) (by omega)) (tbV (N + 2) (by omega)) hG7 (memL_tail (tbV (N + 1) (by omega)) hDbc hG6 hNaG6))) hRkA hBa
  have hVB8 := valid_lazyId_at (tb8 (by omega) hp) (tbV (N + 2) (by omega)) (tbV (N + 3) (by omega)) (tbV (N + 7) (by omega)) (termBelow_consL (tbV (N + 3) (by omega)) hG8) (tbV (N + 12) (by omega)) (tb8 (by omega) hr) (tb8 (by omega) hs)
    hNormB hOkB hNegB (memL_tail (tbV (N + 2) (by omega)) (tbV (N + 3) (by omega)) hG8 (memL_head (tbV (N + 2) (by omega)) hG7)) (memL_head (tbV (N + 3) (by omega)) hG8) hRkB hBb
  have hAnd2 := valid_and paOracle (tb8 (by omega) hp) (tbV N (by omega)) (tbV (N + 3) (by omega))
    (termBelow_tagT 7 (termBelow_tagLazyId (tbV N (by omega)))) (termBelow_tagT 7 (termBelow_tagLazyId (tbV (N + 2) (by omega))))
    hG8 (tbV (N + 14) (by omega)) (tbV (N + 11) (by omega)) (tbV (N + 12) (by omega)) (tb8 (by omega) hr) (tb8 (by omega) hs)
    (repeatOmegaO_isCNF (termBelow_zeroO 800) (termBelow_add (termBelow_mul (termBelow_num 800 4) (tbV (N + 10) (by omega))) (termBelow_num 800 3)) (tbV (N + 14) (by omega)) isCNF_zero hB3)
    (normLeP_4mul_add_of_cap (tb8 (by omega) hp) (tb8 (by omega) hctx) (tb8 (by omega) hcap) (tbV (N + 10) (by omega)) (tbV (N + 14) (by omega)) (tb8 (by omega) hs) (w hep) (w hcapEq) hB3 hMLe (by omega))
    (memL_tail hD2 (tbV (N + 2) (by omega)) hG7 (memL_tail hD2 hDbc hG6 hD2G6)) hOkD2
    (ltO_4mul_of_le (tbV (N + 6) (by omega)) (tbV (N + 10) (by omega)) (tbV (N + 11) (by omega)) (tbV (N + 14) (by omega)) hKaLeM (by omega) hBa hB3)
    (ltO_4mul_of_le (tbV (N + 7) (by omega)) (tbV (N + 10) (by omega)) (tbV (N + 12) (by omega)) (tbV (N + 14) (by omega)) hKbLeM (by omega) hBb hB3)
    hVA8 hVB8
  have hVC7 := valid_lazyId_at (tb8 (by omega) hp) (tbV (N + 4) (by omega)) (tbV (N + 5) (by omega)) (tbV (N + 8) (by omega)) (termBelow_consL (tbV (N + 5) (by omega)) hG7) (tbV (N + 13) (by omega)) (tb8 (by omega) hr) (tb8 (by omega) hs)
    hNormC hOkC hNegC (memL_tail (tbV (N + 4) (by omega)) (tbV (N + 5) (by omega)) hG7 (memL_tail (tbV (N + 4) (by omega)) hDbc hG6 (memL_head (tbV (N + 4) (by omega)) hG5))) (memL_head (tbV (N + 5) (by omega)) hG7) hRkC hBc
  let dAnd2 := pAnd (.var N) (.var (N + 3)) (pLazy (tagLazyId (.var N))) (pLazy (tagLazyId (.var (N + 2))))
  have hdAnd2 : TermBelow 800 dAnd2 := termBelow_tagT 3 (termBelow_pair4T (tbV N (by omega)) (tbV (N + 3) (by omega))
    (termBelow_tagT 7 (termBelow_tagLazyId (tbV N (by omega)))) (termBelow_tagT 7 (termBelow_tagLazyId (tbV (N + 2) (by omega)))))
  have hAndBc := valid_and paOracle (tb8 (by omega) hp) (tbV (N + 2) (by omega)) (tbV (N + 5) (by omega)) hdAnd2
    (termBelow_tagT 7 (termBelow_tagLazyId (tbV (N + 4) (by omega)))) hG7 (tbV (N + 15) (by omega)) (tbV (N + 14) (by omega)) (tbV (N + 13) (by omega)) (tb8 (by omega) hr) (tb8 (by omega) hs)
    (repeatOmegaO_isCNF (termBelow_zeroO 800) (termBelow_add (termBelow_mul (termBelow_num 800 4) (tbV (N + 10) (by omega))) (termBelow_num 800 4)) (tbV (N + 15) (by omega)) isCNF_zero hB4)
    (normLeP_4mul_add_of_cap (tb8 (by omega) hp) (tb8 (by omega) hctx) (tb8 (by omega) hcap) (tbV (N + 10) (by omega)) (tbV (N + 15) (by omega)) (tb8 (by omega) hs) (w hep) (w hcapEq) hB4 hMLe (by omega))
    (memL_head hDbc hG6) hOkDbc
    (ltO_4mul_of_le (tbV (N + 10) (by omega)) (tbV (N + 10) (by omega)) (tbV (N + 14) (by omega)) (tbV (N + 15) (by omega)) (leRefl _) (by omega) hB3 hB4)
    (ltO_4mul_of_le (tbV (N + 8) (by omega)) (tbV (N + 10) (by omega)) (tbV (N + 13) (by omega)) (tbV (N + 15) (by omega)) hKcLeM (by omega) hBc hB4)
    hAnd2 hVC7
  have hVA6 := valid_lazyId_at (tb8 (by omega) hp) (tbV N (by omega)) (tbV (N + 1) (by omega)) (tbV (N + 6) (by omega)) (termBelow_consL (tbV N (by omega)) hG6) (tbV (N + 11) (by omega)) (tb8 (by omega) hr) (tb8 (by omega) hs)
    hNormA hOkA hNegA (memL_head (tbV N (by omega)) hG6) (memL_tail (tbV (N + 1) (by omega)) (tbV N (by omega)) hG6 hNaG6) hRkA hBa
  let dAndBc := pAnd (.var (N + 2)) (.var (N + 5)) dAnd2 (pLazy (tagLazyId (.var (N + 4))))
  have hdAndBc : TermBelow 800 dAndBc := termBelow_tagT 3 (termBelow_pair4T (tbV (N + 2) (by omega)) (tbV (N + 5) (by omega)) hdAnd2 (termBelow_tagT 7 (termBelow_tagLazyId (tbV (N + 4) (by omega)))))
  have hAnd1 := valid_and paOracle (tb8 (by omega) hp) (tbV N (by omega)) hDbc (termBelow_tagT 7 (termBelow_tagLazyId (tbV N (by omega)))) hdAndBc
    hG6 (tbV (N + 16) (by omega)) (tbV (N + 11) (by omega)) (tbV (N + 15) (by omega)) (tb8 (by omega) hr) (tb8 (by omega) hs)
    (repeatOmegaO_isCNF (termBelow_zeroO 800) (termBelow_add (termBelow_mul (termBelow_num 800 4) (tbV (N + 10) (by omega))) (termBelow_num 800 5)) (tbV (N + 16) (by omega)) isCNF_zero hB5)
    (normLeP_4mul_add_of_cap (tb8 (by omega) hp) (tb8 (by omega) hctx) (tb8 (by omega) hcap) (tbV (N + 10) (by omega)) (tbV (N + 16) (by omega)) (tb8 (by omega) hs) (w hep) (w hcapEq) hB5 hMLe (by omega))
    hD1G6 hOkD1
    (ltO_4mul_of_le (tbV (N + 6) (by omega)) (tbV (N + 10) (by omega)) (tbV (N + 11) (by omega)) (tbV (N + 16) (by omega)) hKaLeM (by omega) hBa hB5)
    (ltO_4mul_of_le (tbV (N + 10) (by omega)) (tbV (N + 10) (by omega)) (tbV (N + 15) (by omega)) (tbV (N + 16) (by omega)) (leRefl _) (by omega) hB4 hB5)
    hVA6 hAndBc
  let d0 := pAnd (.var N) Dbc (pLazy (tagLazyId (.var N))) dAndBc
  let d1 := pOr2 (.var (N + 1)) (.var (N + 4)) d0
  let d2 := pOr1 (.var (N + 1)) (.var (N + 4)) d1
  let d3 := pOr2 D2 D3 d2
  let d4 := pOr1 D2 D3 d3
  let d5 := pOr2 D1 R1 d4
  have hd0 : TermBelow 800 d0 := termBelow_tagT 3 (termBelow_pair4T (tbV N (by omega)) hDbc (termBelow_tagT 7 (termBelow_tagLazyId (tbV N (by omega)))) hdAndBc)
  have hd1 : TermBelow 800 d1 := termBelow_tagT 2 (termBelow_pair3T (tbV (N + 1) (by omega)) (tbV (N + 4) (by omega)) hd0)
  have hd2 : TermBelow 800 d2 := termBelow_tagT 1 (termBelow_pair3T (tbV (N + 1) (by omega)) (tbV (N + 4) (by omega)) hd1)
  have hd3 : TermBelow 800 d3 := termBelow_tagT 2 (termBelow_pair3T hD2 hD3 hd2)
  have hd4 : TermBelow 800 d4 := termBelow_tagT 1 (termBelow_pair3T hD2 hD3 hd3)
  have hd5 : TermBelow 800 d5 := termBelow_tagT 2 (termBelow_pair3T hD1 hR1 hd4)
  have hO1 := valid_or2_4mul (tb8 (by omega) hp) (tb8 (by omega) hctx) (tb8 (by omega) hcap) (tbV (N + 1) (by omega)) (tbV (N + 4) (by omega)) hd0 hG5 (tbV (N + 10) (by omega)) (tbV (N + 16) (by omega)) (tbV (N + 17) (by omega)) (tb8 (by omega) hr) (tb8 (by omega) hs)
    (w hep) (w hcapEq) hMLe (by omega) (by omega) hB5 hB7 (memL_tail hD3 (tbV (N + 1) (by omega)) hG4 (memL_head hD3 hG3)) hOkD3 hAnd1
  have hO2 := valid_or1_4mul (tb8 (by omega) hp) (tb8 (by omega) hctx) (tb8 (by omega) hcap) (tbV (N + 1) (by omega)) (tbV (N + 4) (by omega)) hd1 hG4 (tbV (N + 10) (by omega)) (tbV (N + 17) (by omega)) (tbV (N + 18) (by omega)) (tb8 (by omega) hr) (tb8 (by omega) hs)
    (w hep) (w hcapEq) hMLe (by omega) (by omega) hB7 hB9 (memL_head hD3 hG3) hOkD3 hO1
  have hO3 := valid_or2_4mul (tb8 (by omega) hp) (tb8 (by omega) hctx) (tb8 (by omega) hcap) hD2 hD3 hd2 hG3 (tbV (N + 10) (by omega)) (tbV (N + 18) (by omega)) (tbV (N + 19) (by omega)) (tb8 (by omega) hr) (tb8 (by omega) hs)
    (w hep) (w hcapEq) hMLe (by omega) (by omega) hB9 hB11 (memL_tail hR1 hD2 hG2 (memL_head hR1 hG1)) hOkR1 hO2
  have hO4 := valid_or1_4mul (tb8 (by omega) hp) (tb8 (by omega) hctx) (tb8 (by omega) hcap) hD2 hD3 hd3 hG2 (tbV (N + 10) (by omega)) (tbV (N + 19) (by omega)) (tbV (N + 20) (by omega)) (tb8 (by omega) hr) (tb8 (by omega) hs)
    (w hep) (w hcapEq) hMLe (by omega) (by omega) hB11 hB13 (memL_head hR1 hG1) hOkR1 hO3
  have hO5 := valid_or2_4mul (tb8 (by omega) hp) (tb8 (by omega) hctx) (tb8 (by omega) hcap) hD1 hR1 hd4 hG1 (tbV (N + 10) (by omega)) (tbV (N + 20) (by omega)) (tbV (N + 21) (by omega)) (tb8 (by omega) hr) (tb8 (by omega) hs)
    (w hep) (w hcapEq) hMLe (by omega) (by omega) hB13 hB15 (memL_tail hfExp hD1 (tb8 (by omega) hG) hMemExp) hOkExp hO4
  have hO6 := valid_or1_4mul (tb8 (by omega) hp) (tb8 (by omega) hctx) (tb8 (by omega) hcap) hD1 hR1 hd5 (tb8 (by omega) hG) (tbV (N + 10) (by omega)) (tbV (N + 21) (by omega)) (tbV (N + 22) (by omega)) (tb8 (by omega) hr) (tb8 (by omega) hs)
    (w hep) (w hcapEq) hMLe (by omega) (by omega) hB15 hB17 hMemExp hOkExp hO5
  exact stepRes_of_finite (tb8 (by omega) hp) (termBelow_tagT 1 (termBelow_pair3T hD1 hR1 hd5))
    (tb8 (by omega) hG) (termBelow_add (termBelow_mul (termBelow_num 800 4) (tbV (N + 10) (by omega))) (termBelow_num 800 17))
    (tbV (N + 22) (by omega)) (tb8 (by omega) hi) (tb8 (by omega) hα) (tb8 (by omega) hr) (tb8 (by omega) hs)
    hO6 hB17 (w hrepα) (w hnormα)

/-- Case 5 (Contra): `p_o = impO (impO (negO b) (negO a)) (impO a b)`. -/
theorem lazyRow_case5_contra {Δ : List Form} {N : Nat}
    {p ctx cap rb i env p_o f Γ α r s a b : Term}
    (hN : N + 18 ≤ 800) (hΔ : CtxFreeBelow N Δ)
    (hp : TermBelow N p) (hctx : TermBelow N ctx) (hcap : TermBelow N cap)
    (hi : TermBelow N i) (henv : TermBelow N env) (hpo : TermBelow N p_o)
    (hf : TermBelow N f) (hG : TermBelow N Γ) (hα : TermBelow N α) (hr : TermBelow N r) (hs : TermBelow N s)
    (ha : TermBelow N a) (hb : TermBelow N b)
    (hep : Prov Δ (.eq p (pairT ctx cap))) (hcapEq : Prov Δ (.eq cap (capOf rb))) (hpoLe : Prov Δ (.le p_o rb))
    (heo : Prov Δ (EnvOk nilL env)) (heb : Prov Δ (EnvBound env s))
    (hcl : Prov Δ (CloseF .zero env p_o f)) (hmem : Prov Δ (MemL f Γ))
    (hrepα : Prov Δ (RepeatOmegaO oneO (rowOrdCount i) α)) (hnormα : Prov Δ (NormLeP p α s))
    (hpoEq : Prov Δ (.eq p_o (impO (impO (negO b) (negO a)) (impO a b))))
    (hFA : Prov Δ (IsFormO a)) (hFB : Prov Δ (IsFormO b)) :
    Prov Δ (StepRes paOracle p Γ α r s) := by
  have hQ : AllFreeBelow N (StepRes paOracle p Γ α r s) := allFreeBelow_stepRes paOracle hp hG hα hr hs
  -- N: a', N+1: na, N+2: b', N+3: nb, N+4: ka, N+5: kb, N+6: m, N+7..N+13: 4ka+2, 4kb+2, 4m+3,5,7,9,11
  refine withCloseFPos (by omega) hΔ hQ henv ha (tb8 (by omega) hs) hFA heb fun hΔ => ?_
  refine withCloseFNeg (by omega) hΔ (allFreeBelow_mono (by omega) hQ) (termBelow_mono (by omega) henv) (termBelow_mono (by omega) ha) (tb8 (by omega) hs) (weakHead hFA) (weakHead heb) fun hΔ => ?_
  refine withCloseFPos (by omega) hΔ (allFreeBelow_mono (by omega) hQ) (termBelow_mono (by omega) henv) (termBelow_mono (by omega) hb) (tb8 (by omega) hs) (weakHead (weakHead hFB)) (weakHead (weakHead heb)) fun hΔ => ?_
  refine withCloseFNeg (by omega) hΔ (allFreeBelow_mono (by omega) hQ) (termBelow_mono (by omega) henv) (termBelow_mono (by omega) hb) (tb8 (by omega) hs) (weakHead (weakHead (weakHead hFB))) (weakHead (weakHead (weakHead heb))) fun hΔ => ?_
  refine liftG Δ (by intro g hg; repeat (first | exact hg | apply List.mem_cons_of_mem)) fun w4 => ?_
  refine useH (closeF_formOk (termBelow_zero 800) (tb8 (by omega) henv) (tb8 (by omega) ha) (tbV N (by omega)) (termBelow_nilL 800) (assume (by simp)) (w4 heo)) fun hOkA4 => ?_
  refine useH (closeF_formOk (termBelow_zero 800) (tb8 (by omega) henv) (tb8 (by omega) hb) (tbV (N + 2) (by omega)) (termBelow_nilL 800) (assume (by simp)) (w4 heo)) fun hOkB4 => ?_
  refine withRankF (by omega) hΔ (allFreeBelow_mono (by omega) hQ) (termBelow_nilL 800) (tbV N (by omega)) hOkA4 fun hΔ => ?_
  refine withRankF (by omega) hΔ (allFreeBelow_mono (by omega) hQ) (termBelow_nilL 800) (tbV (N + 2) (by omega)) (weakHead hOkB4) fun hΔ => ?_
  refine withMaxN (by omega) hΔ (allFreeBelow_mono (by omega) hQ) (tbV (N + 4) (by omega)) (tbV (N + 5) (by omega)) fun hΔ => ?_
  refine withRep0 (by omega) hΔ (allFreeBelow_mono (by omega) hQ) (termBelow_add (termBelow_mul (termBelow_num _ 4) (tbV (N + 4) (by omega))) (termBelow_num _ 2)) fun hΔ => ?_
  refine withRep0 (by omega) hΔ (allFreeBelow_mono (by omega) hQ) (termBelow_add (termBelow_mul (termBelow_num _ 4) (tbV (N + 5) (by omega))) (termBelow_num _ 2)) fun hΔ => ?_
  refine withRep0 (by omega) hΔ (allFreeBelow_mono (by omega) hQ) (termBelow_add (termBelow_mul (termBelow_num _ 4) (tbV (N + 6) (by omega))) (termBelow_num _ 3)) fun hΔ => ?_
  refine withRep0 (by omega) hΔ (allFreeBelow_mono (by omega) hQ) (termBelow_add (termBelow_mul (termBelow_num _ 4) (tbV (N + 6) (by omega))) (termBelow_num _ 5)) fun hΔ => ?_
  refine withRep0 (by omega) hΔ (allFreeBelow_mono (by omega) hQ) (termBelow_add (termBelow_mul (termBelow_num _ 4) (tbV (N + 6) (by omega))) (termBelow_num _ 7)) fun hΔ => ?_
  refine withRep0 (by omega) hΔ (allFreeBelow_mono (by omega) hQ) (termBelow_add (termBelow_mul (termBelow_num _ 4) (tbV (N + 6) (by omega))) (termBelow_num _ 9)) fun hΔ => ?_
  refine withRep0 (by omega) hΔ (allFreeBelow_mono (by omega) hQ) (termBelow_add (termBelow_mul (termBelow_num _ 4) (tbV (N + 6) (by omega))) (termBelow_num _ 11)) fun _ => ?_
  refine liftG Δ (by intro g hg; repeat (first | exact hg | apply List.mem_cons_of_mem)) fun w => ?_
  refine memG (a := CloseF .zero env a (.var N)) (by simp) fun hClA' => ?_
  refine memG (a := CloseF (.succ .zero) env a (.var (N + 1))) (by simp) fun hClNa => ?_
  refine memG (a := CloseF .zero env b (.var (N + 2))) (by simp) fun hClB' => ?_
  refine memG (a := CloseF (.succ .zero) env b (.var (N + 3))) (by simp) fun hClNb => ?_
  refine memG (a := RankF (.var N) (.var (N + 4))) (by simp) fun hRkA => ?_
  refine memG (a := RankF (.var (N + 2)) (.var (N + 5))) (by simp) fun hRkB => ?_
  refine memG (a := MaxN (.var (N + 4)) (.var (N + 5)) (.var (N + 6))) (by simp) fun hM => ?_
  refine memG (a := RepeatOmegaO zeroO (.add (.mul (.num 4) (.var (N + 4))) (.num 2)) (.var (N + 7))) (by simp) fun hBa => ?_
  refine memG (a := RepeatOmegaO zeroO (.add (.mul (.num 4) (.var (N + 5))) (.num 2)) (.var (N + 8))) (by simp) fun hBb => ?_
  refine memG (a := RepeatOmegaO zeroO (.add (.mul (.num 4) (.var (N + 6))) (.num 3)) (.var (N + 9))) (by simp) fun hB3 => ?_
  refine memG (a := RepeatOmegaO zeroO (.add (.mul (.num 4) (.var (N + 6))) (.num 5)) (.var (N + 10))) (by simp) fun hB5 => ?_
  refine memG (a := RepeatOmegaO zeroO (.add (.mul (.num 4) (.var (N + 6))) (.num 7)) (.var (N + 11))) (by simp) fun hB7 => ?_
  refine memG (a := RepeatOmegaO zeroO (.add (.mul (.num 4) (.var (N + 6))) (.num 9)) (.var (N + 12))) (by simp) fun hB9 => ?_
  refine memG (a := RepeatOmegaO zeroO (.add (.mul (.num 4) (.var (N + 6))) (.num 11)) (.var (N + 13))) (by simp) fun hB11 => ?_
  let D1 := andF (.var (N + 3)) (.var N); let D2 := orF (.var (N + 1)) (.var (N + 2)); let fExp := orF D1 D2
  have hD1 : TermBelow 800 D1 := termBelow_andF (tbV (N + 3) (by omega)) (tbV N (by omega))
  have hD2 : TermBelow 800 D2 := termBelow_orF (tbV (N + 1) (by omega)) (tbV (N + 2) (by omega))
  have hfExp : TermBelow 800 fExp := termBelow_orF hD1 hD2
  have hClExp := closeF_imp_pos (tb8 (by omega) henv)
    (termBelow_impO (termBelow_negO (tb8 (by omega) hb)) (termBelow_negO (tb8 (by omega) ha)))
    (termBelow_impO (tb8 (by omega) ha) (tb8 (by omega) hb)) hD1 hD2
    (closeF_imp_neg (tb8 (by omega) henv) (termBelow_negO (tb8 (by omega) hb)) (termBelow_negO (tb8 (by omega) ha)) (tbV (N + 3) (by omega)) (tbV N (by omega))
      (closeF_neg_pos (tb8 (by omega) henv) (tb8 (by omega) hb) (tbV (N + 3) (by omega)) hClNb)
      (closeF_neg_neg (tb8 (by omega) henv) (tb8 (by omega) ha) (tbV N (by omega)) hClA'))
    (closeF_imp_pos (tb8 (by omega) henv) (tb8 (by omega) ha) (tb8 (by omega) hb) (tbV (N + 1) (by omega)) (tbV (N + 2) (by omega)) hClNa hClB')
  have hFEq := closeF_unique (termBelow_zero 800) (tb8 (by omega) henv)
    (termBelow_impO (termBelow_impO (termBelow_negO (tb8 (by omega) hb)) (termBelow_negO (tb8 (by omega) ha))) (termBelow_impO (tb8 (by omega) ha) (tb8 (by omega) hb)))
    (tb8 (by omega) hf) hfExp
    (closeF_congr (termBelow_zero 800) (tb8 (by omega) henv) (tb8 (by omega) hpo) (tb8 (by omega) hf)
      (termBelow_zero 800) (tb8 (by omega) henv)
      (termBelow_impO (termBelow_impO (termBelow_negO (tb8 (by omega) hb)) (termBelow_negO (tb8 (by omega) ha))) (termBelow_impO (tb8 (by omega) ha) (tb8 (by omega) hb)))
      (tb8 (by omega) hf) (eqRefl _) (eqRefl _) (w hpoEq) (eqRefl _) (w hcl)) hClExp
  have hMemExp := memL_congr (tb8 (by omega) hf) (tb8 (by omega) hG) hfExp (tb8 (by omega) hG) hFEq (eqRefl _) (w hmem)
  have hOkA := closeF_formOk (termBelow_zero 800) (tb8 (by omega) henv) (tb8 (by omega) ha) (tbV N (by omega)) (termBelow_nilL 800) hClA' (w heo)
  have hOkNa := closeF_formOk (termBelow_num 800 1) (tb8 (by omega) henv) (tb8 (by omega) ha) (tbV (N + 1) (by omega)) (termBelow_nilL 800) hClNa (w heo)
  have hOkB := closeF_formOk (termBelow_zero 800) (tb8 (by omega) henv) (tb8 (by omega) hb) (tbV (N + 2) (by omega)) (termBelow_nilL 800) hClB' (w heo)
  have hOkNb := closeF_formOk (termBelow_num 800 1) (tb8 (by omega) henv) (tb8 (by omega) hb) (tbV (N + 3) (by omega)) (termBelow_nilL 800) hClNb (w heo)
  have hOkD1 := formOk_and (termBelow_nilL 800) (tbV (N + 3) (by omega)) (tbV N (by omega)) hOkNb hOkA
  have hOkD2 := formOk_or (termBelow_nilL 800) (tbV (N + 1) (by omega)) (tbV (N + 2) (by omega)) hOkNa hOkB
  have hOkExp := formOk_or (termBelow_nilL 800) hD1 hD2 hOkD1 hOkD2
  have hR2 := leTransCtx (leRwR _ (eqSymm (w hpoEq)) (le_impO_right _ _)) (w hpoLe)
  have hKaLe := leTransCtx (closeF_rankF_le (termBelow_zero 800) (tb8 (by omega) henv) (tb8 (by omega) ha) (tbV N (by omega)) (tbV (N + 4) (by omega)) hClA' hRkA) (leTransCtx (le_impO_left _ _) hR2)
  have hKbLe := leTransCtx (closeF_rankF_le (termBelow_zero 800) (tb8 (by omega) henv) (tb8 (by omega) hb) (tbV (N + 2) (by omega)) (tbV (N + 5) (by omega)) hClB' hRkB) (leTransCtx (le_impO_right _ _) hR2)
  have hMLe := maxN_le_of_le_le hM hKaLe hKbLe
  let G1 := consL D1 Γ; let G2 := consL D2 G1; let G3 := consL (.var (N + 1)) G2; let G4 := consL (.var (N + 2)) G3
  have hG1 : TermBelow 800 G1 := termBelow_consL hD1 (tb8 (by omega) hG)
  have hG2 : TermBelow 800 G2 := termBelow_consL hD2 hG1
  have hG3 : TermBelow 800 G3 := termBelow_consL (tbV (N + 1) (by omega)) hG2
  have hG4 : TermBelow 800 G4 := termBelow_consL (tbV (N + 2) (by omega)) hG3
  have hVB := valid_lazyId_at (tb8 (by omega) hp) (tbV (N + 2) (by omega)) (tbV (N + 3) (by omega)) (tbV (N + 5) (by omega)) (termBelow_consL (tbV (N + 3) (by omega)) hG4) (tbV (N + 8) (by omega)) (tb8 (by omega) hr) (tb8 (by omega) hs)
    (normLeP_4mul_add_of_cap (tb8 (by omega) hp) (tb8 (by omega) hctx) (tb8 (by omega) hcap) (tbV (N + 5) (by omega)) (tbV (N + 8) (by omega)) (tb8 (by omega) hs) (w hep) (w hcapEq) hBb hKbLe (by omega))
    hOkB (negF_closeF (tb8 (by omega) henv) (tb8 (by omega) hb) (tbV (N + 2) (by omega)) (tbV (N + 3) (by omega)) hClB' hClNb)
    (memL_tail (tbV (N + 2) (by omega)) (tbV (N + 3) (by omega)) hG4 (memL_head (tbV (N + 2) (by omega)) hG3)) (memL_head (tbV (N + 3) (by omega)) hG4) hRkB hBb
  have hVA := valid_lazyId_at (tb8 (by omega) hp) (tbV N (by omega)) (tbV (N + 1) (by omega)) (tbV (N + 4) (by omega)) (termBelow_consL (tbV N (by omega)) hG4) (tbV (N + 7) (by omega)) (tb8 (by omega) hr) (tb8 (by omega) hs)
    (normLeP_4mul_add_of_cap (tb8 (by omega) hp) (tb8 (by omega) hctx) (tb8 (by omega) hcap) (tbV (N + 4) (by omega)) (tbV (N + 7) (by omega)) (tb8 (by omega) hs) (w hep) (w hcapEq) hBa hKaLe (by omega))
    hOkA (negF_closeF (tb8 (by omega) henv) (tb8 (by omega) ha) (tbV N (by omega)) (tbV (N + 1) (by omega)) hClA' hClNa)
    (memL_head (tbV N (by omega)) hG4) (memL_tail (tbV (N + 1) (by omega)) (tbV N (by omega)) hG4 (memL_tail (tbV (N + 1) (by omega)) (tbV (N + 2) (by omega)) hG3 (memL_head (tbV (N + 1) (by omega)) hG2))) hRkA hBa
  have hAnd := valid_and paOracle (tb8 (by omega) hp) (tbV (N + 3) (by omega)) (tbV N (by omega))
    (termBelow_tagT 7 (termBelow_tagLazyId (tbV (N + 2) (by omega)))) (termBelow_tagT 7 (termBelow_tagLazyId (tbV N (by omega))))
    hG4 (tbV (N + 9) (by omega)) (tbV (N + 8) (by omega)) (tbV (N + 7) (by omega)) (tb8 (by omega) hr) (tb8 (by omega) hs)
    (repeatOmegaO_isCNF (termBelow_zeroO 800) (termBelow_add (termBelow_mul (termBelow_num 800 4) (tbV (N + 6) (by omega))) (termBelow_num 800 3)) (tbV (N + 9) (by omega)) isCNF_zero hB3)
    (normLeP_4mul_add_of_cap (tb8 (by omega) hp) (tb8 (by omega) hctx) (tb8 (by omega) hcap) (tbV (N + 6) (by omega)) (tbV (N + 9) (by omega)) (tb8 (by omega) hs) (w hep) (w hcapEq) hB3 hMLe (by omega))
    (memL_tail hD1 (tbV (N + 2) (by omega)) hG3 (memL_tail hD1 (tbV (N + 1) (by omega)) hG2 (memL_tail hD1 hD2 hG1 (memL_head hD1 (tb8 (by omega) hG))))) hOkD1
    (ltO_4mul_of_le (tbV (N + 5) (by omega)) (tbV (N + 6) (by omega)) (tbV (N + 8) (by omega)) (tbV (N + 9) (by omega)) (maxN_le_right hM) (by omega) hBb hB3)
    (ltO_4mul_of_le (tbV (N + 4) (by omega)) (tbV (N + 6) (by omega)) (tbV (N + 7) (by omega)) (tbV (N + 9) (by omega)) (maxN_le_left hM) (by omega) hBa hB3)
    hVB hVA
  let d0 := pAnd (.var (N + 3)) (.var N) (pLazy (tagLazyId (.var (N + 2)))) (pLazy (tagLazyId (.var N)))
  let d1 := pOr2 (.var (N + 1)) (.var (N + 2)) d0; let d2 := pOr1 (.var (N + 1)) (.var (N + 2)) d1; let d3 := pOr2 D1 D2 d2
  have hd0 : TermBelow 800 d0 := termBelow_tagT 3 (termBelow_pair4T (tbV (N + 3) (by omega)) (tbV N (by omega)) (termBelow_tagT 7 (termBelow_tagLazyId (tbV (N + 2) (by omega)))) (termBelow_tagT 7 (termBelow_tagLazyId (tbV N (by omega)))))
  have hd1 : TermBelow 800 d1 := termBelow_tagT 2 (termBelow_pair3T (tbV (N + 1) (by omega)) (tbV (N + 2) (by omega)) hd0)
  have hd2 : TermBelow 800 d2 := termBelow_tagT 1 (termBelow_pair3T (tbV (N + 1) (by omega)) (tbV (N + 2) (by omega)) hd1)
  have hd3 : TermBelow 800 d3 := termBelow_tagT 2 (termBelow_pair3T hD1 hD2 hd2)
  have hO1 := valid_or2_4mul (tb8 (by omega) hp) (tb8 (by omega) hctx) (tb8 (by omega) hcap) (tbV (N + 1) (by omega)) (tbV (N + 2) (by omega)) hd0 hG3 (tbV (N + 6) (by omega)) (tbV (N + 9) (by omega)) (tbV (N + 10) (by omega)) (tb8 (by omega) hr) (tb8 (by omega) hs)
    (w hep) (w hcapEq) hMLe (by omega) (by omega) hB3 hB5 (memL_tail hD2 (tbV (N + 1) (by omega)) hG2 (memL_head hD2 hG1)) hOkD2 hAnd
  have hO2 := valid_or1_4mul (tb8 (by omega) hp) (tb8 (by omega) hctx) (tb8 (by omega) hcap) (tbV (N + 1) (by omega)) (tbV (N + 2) (by omega)) hd1 hG2 (tbV (N + 6) (by omega)) (tbV (N + 10) (by omega)) (tbV (N + 11) (by omega)) (tb8 (by omega) hr) (tb8 (by omega) hs)
    (w hep) (w hcapEq) hMLe (by omega) (by omega) hB5 hB7 (memL_head hD2 hG1) hOkD2 hO1
  have hO3 := valid_or2_4mul (tb8 (by omega) hp) (tb8 (by omega) hctx) (tb8 (by omega) hcap) hD1 hD2 hd2 hG1 (tbV (N + 6) (by omega)) (tbV (N + 11) (by omega)) (tbV (N + 12) (by omega)) (tb8 (by omega) hr) (tb8 (by omega) hs)
    (w hep) (w hcapEq) hMLe (by omega) (by omega) hB7 hB9 (memL_tail hfExp hD1 (tb8 (by omega) hG) hMemExp) hOkExp hO2
  have hO4 := valid_or1_4mul (tb8 (by omega) hp) (tb8 (by omega) hctx) (tb8 (by omega) hcap) hD1 hD2 hd3 (tb8 (by omega) hG) (tbV (N + 6) (by omega)) (tbV (N + 12) (by omega)) (tbV (N + 13) (by omega)) (tb8 (by omega) hr) (tb8 (by omega) hs)
    (w hep) (w hcapEq) hMLe (by omega) (by omega) hB9 hB11 hMemExp hOkExp hO3
  exact stepRes_of_finite (tb8 (by omega) hp) (termBelow_tagT 1 (termBelow_pair3T hD1 hD2 hd3))
    (tb8 (by omega) hG) (termBelow_add (termBelow_mul (termBelow_num 800 4) (tbV (N + 6) (by omega))) (termBelow_num 800 11))
    (tbV (N + 13) (by omega)) (tb8 (by omega) hi) (tb8 (by omega) hα) (tb8 (by omega) hr) (tb8 (by omega) hs)
    hO4 hB11 (w hrepα) (w hnormα)

/-- Case 6 (AllDist): `p_o = impO (allO x (impO a b)) (impO (allO x a) (allO x b))`. -/
theorem lazyRow_case6_allDist {Δ : List Form} {N : Nat}
    {p ctx cap rb i env p_o f Γ α r s x a b : Term}
    (hN : N + 16 ≤ 800) (hΔ : CtxFreeBelow N Δ)
    (hp : TermBelow N p) (hctx : TermBelow N ctx) (hcap : TermBelow N cap)
    (hi : TermBelow N i) (henv : TermBelow N env) (hpo : TermBelow N p_o)
    (hf : TermBelow N f) (hG : TermBelow N Γ) (hα : TermBelow N α) (hr : TermBelow N r) (hs : TermBelow N s)
    (hx : TermBelow N x) (ha : TermBelow N a) (hb : TermBelow N b)
    (hep : Prov Δ (.eq p (pairT ctx cap))) (hcapEq : Prov Δ (.eq cap (capOf rb))) (hpoLe : Prov Δ (.le p_o rb))
    (heo : Prov Δ (EnvOk nilL env)) (heb : Prov Δ (EnvBound env s))
    (hcl : Prov Δ (CloseF .zero env p_o f)) (hmem : Prov Δ (MemL f Γ))
    (hrepα : Prov Δ (RepeatOmegaO oneO (rowOrdCount i) α)) (hnormα : Prov Δ (NormLeP p α s))
    (hpoEq : Prov Δ (.eq p_o (impO (allO x (impO a b)) (impO (allO x a) (allO x b)))))
    (hFA : Prov Δ (IsFormO a)) (hFB : Prov Δ (IsFormO b)) :
    Prov Δ (StepRes paOracle p Γ α r s) := by
  have hQ : AllFreeBelow N (StepRes paOracle p Γ α r s) := allFreeBelow_stepRes paOracle hp hG hα hr hs
  let env1 := consL (bindVar x) env
  have henv1 : TermBelow N env1 := termBelow_consL (termBelow_bindVar hx) henv
  have hEb1 : Prov Δ (EnvBound env1 s) := envBound_bindVar (tb8 (by omega) hx) (tb8 (by omega) henv) (tb8 (by omega) hs) heb
  -- N: a', N+1: na', N+2: b', N+3: nb', N+4: ka, N+5: kb, N+6: m, N+7..N+11: 4m+8, 10, 12, 14, 16
  refine withCloseFPos (by omega) hΔ hQ henv1 ha (tb8 (by omega) hs) hFA hEb1 fun hΔ => ?_
  refine withCloseFNeg (by omega) hΔ (allFreeBelow_mono (by omega) hQ) (termBelow_mono (by omega) henv1) (termBelow_mono (by omega) ha) (tb8 (by omega) hs) (weakHead hFA) (weakHead hEb1) fun hΔ => ?_
  refine withCloseFPos (by omega) hΔ (allFreeBelow_mono (by omega) hQ) (termBelow_mono (by omega) henv1) (termBelow_mono (by omega) hb) (tb8 (by omega) hs) (weakHead (weakHead hFB)) (weakHead (weakHead hEb1)) fun hΔ => ?_
  refine withCloseFNeg (by omega) hΔ (allFreeBelow_mono (by omega) hQ) (termBelow_mono (by omega) henv1) (termBelow_mono (by omega) hb) (tb8 (by omega) hs) (weakHead (weakHead (weakHead hFB))) (weakHead (weakHead (weakHead hEb1))) fun hΔ => ?_
  refine liftG Δ (by intro g hg; repeat (first | exact hg | apply List.mem_cons_of_mem)) fun w4 => ?_
  have hEo1 := envOk_bindVar (termBelow_nilL 800) (tb8 (by omega) hx) (tb8 (by omega) henv) (w4 heo)
  refine useH (closeF_formOk (termBelow_zero 800) (tb8 (by omega) henv1) (tb8 (by omega) ha) (tbV N (by omega)) (termBelow_consL (tb8 (by omega) hx) (termBelow_nilL 800)) (assume (by simp)) hEo1) fun hOkA4 => ?_
  refine useH (closeF_formOk (termBelow_zero 800) (tb8 (by omega) henv1) (tb8 (by omega) hb) (tbV (N + 2) (by omega)) (termBelow_consL (tb8 (by omega) hx) (termBelow_nilL 800)) (assume (by simp)) hEo1) fun hOkB4 => ?_
  refine withRankF (by omega) hΔ (allFreeBelow_mono (by omega) hQ) (termBelow_consL (tb8 (by omega) hx) (termBelow_nilL 800)) (tbV N (by omega)) hOkA4 fun hΔ => ?_
  refine withRankF (by omega) hΔ (allFreeBelow_mono (by omega) hQ) (termBelow_consL (tb8 (by omega) hx) (termBelow_nilL 800)) (tbV (N + 2) (by omega)) (weakHead hOkB4) fun hΔ => ?_
  refine withMaxN (by omega) hΔ (allFreeBelow_mono (by omega) hQ) (tbV (N + 4) (by omega)) (tbV (N + 5) (by omega)) fun hΔ => ?_
  refine withRep0 (by omega) hΔ (allFreeBelow_mono (by omega) hQ) (termBelow_add (termBelow_mul (termBelow_num _ 4) (tbV (N + 6) (by omega))) (termBelow_num _ 8)) fun hΔ => ?_
  refine withRep0 (by omega) hΔ (allFreeBelow_mono (by omega) hQ) (termBelow_add (termBelow_mul (termBelow_num _ 4) (tbV (N + 6) (by omega))) (termBelow_num _ 10)) fun hΔ => ?_
  refine withRep0 (by omega) hΔ (allFreeBelow_mono (by omega) hQ) (termBelow_add (termBelow_mul (termBelow_num _ 4) (tbV (N + 6) (by omega))) (termBelow_num _ 12)) fun hΔ => ?_
  refine withRep0 (by omega) hΔ (allFreeBelow_mono (by omega) hQ) (termBelow_add (termBelow_mul (termBelow_num _ 4) (tbV (N + 6) (by omega))) (termBelow_num _ 14)) fun hΔ => ?_
  refine withRep0 (by omega) hΔ (allFreeBelow_mono (by omega) hQ) (termBelow_add (termBelow_mul (termBelow_num _ 4) (tbV (N + 6) (by omega))) (termBelow_num _ 16)) fun _ => ?_
  refine liftG Δ (by intro g hg; repeat (first | exact hg | apply List.mem_cons_of_mem)) fun w => ?_
  refine memG (a := CloseF .zero env1 a (.var N)) (by simp) fun hClA' => ?_
  refine memG (a := CloseF (.succ .zero) env1 a (.var (N + 1))) (by simp) fun hClNa' => ?_
  refine memG (a := CloseF .zero env1 b (.var (N + 2))) (by simp) fun hClB' => ?_
  refine memG (a := CloseF (.succ .zero) env1 b (.var (N + 3))) (by simp) fun hClNb' => ?_
  refine memG (a := RankF (.var N) (.var (N + 4))) (by simp) fun hRkA => ?_
  refine memG (a := RankF (.var (N + 2)) (.var (N + 5))) (by simp) fun hRkB => ?_
  refine memG (a := MaxN (.var (N + 4)) (.var (N + 5)) (.var (N + 6))) (by simp) fun hM => ?_
  refine memG (a := RepeatOmegaO zeroO (.add (.mul (.num 4) (.var (N + 6))) (.num 8)) (.var (N + 7))) (by simp) fun hB8 => ?_
  refine memG (a := RepeatOmegaO zeroO (.add (.mul (.num 4) (.var (N + 6))) (.num 10)) (.var (N + 8))) (by simp) fun hB10 => ?_
  refine memG (a := RepeatOmegaO zeroO (.add (.mul (.num 4) (.var (N + 6))) (.num 12)) (.var (N + 9))) (by simp) fun hB12 => ?_
  refine memG (a := RepeatOmegaO zeroO (.add (.mul (.num 4) (.var (N + 6))) (.num 14)) (.var (N + 10))) (by simp) fun hB14 => ?_
  refine memG (a := RepeatOmegaO zeroO (.add (.mul (.num 4) (.var (N + 6))) (.num 16)) (.var (N + 11))) (by simp) fun hB16 => ?_
  let F1 := exF x (andF (.var N) (.var (N + 3))); let F2 := exF x (.var (N + 1)); let F3 := allF x (.var (N + 2))
  let R1 := orF F2 F3; let fExp := orF F1 R1
  have hF1 : TermBelow 800 F1 := termBelow_exF (tb8 (by omega) hx) (termBelow_andF (tbV N (by omega)) (tbV (N + 3) (by omega)))
  have hF2 : TermBelow 800 F2 := termBelow_exF (tb8 (by omega) hx) (tbV (N + 1) (by omega))
  have hF3 : TermBelow 800 F3 := termBelow_allF (tb8 (by omega) hx) (tbV (N + 2) (by omega))
  have hR1 : TermBelow 800 R1 := termBelow_orF hF2 hF3
  have hfExp : TermBelow 800 fExp := termBelow_orF hF1 hR1
  have hClExp := closeF_imp_pos (tb8 (by omega) henv)
    (termBelow_allO (tb8 (by omega) hx) (termBelow_impO (tb8 (by omega) ha) (tb8 (by omega) hb)))
    (termBelow_impO (termBelow_allO (tb8 (by omega) hx) (tb8 (by omega) ha)) (termBelow_allO (tb8 (by omega) hx) (tb8 (by omega) hb)))
    hF1 hR1
    (closeF_all_neg (tb8 (by omega) henv) (tb8 (by omega) hx) (termBelow_impO (tb8 (by omega) ha) (tb8 (by omega) hb))
      (termBelow_andF (tbV N (by omega)) (tbV (N + 3) (by omega)))
      (closeF_imp_neg (tb8 (by omega) henv1) (tb8 (by omega) ha) (tb8 (by omega) hb) (tbV N (by omega)) (tbV (N + 3) (by omega)) hClA' hClNb'))
    (closeF_imp_pos (tb8 (by omega) henv) (termBelow_allO (tb8 (by omega) hx) (tb8 (by omega) ha)) (termBelow_allO (tb8 (by omega) hx) (tb8 (by omega) hb)) hF2 hF3
      (closeF_all_neg (tb8 (by omega) henv) (tb8 (by omega) hx) (tb8 (by omega) ha) (tbV (N + 1) (by omega)) hClNa')
      (closeF_all_pos (tb8 (by omega) henv) (tb8 (by omega) hx) (tb8 (by omega) hb) (tbV (N + 2) (by omega)) hClB'))
  have hFEq := closeF_unique (termBelow_zero 800) (tb8 (by omega) henv)
    (termBelow_impO (termBelow_allO (tb8 (by omega) hx) (termBelow_impO (tb8 (by omega) ha) (tb8 (by omega) hb)))
      (termBelow_impO (termBelow_allO (tb8 (by omega) hx) (tb8 (by omega) ha)) (termBelow_allO (tb8 (by omega) hx) (tb8 (by omega) hb))))
    (tb8 (by omega) hf) hfExp
    (closeF_congr (termBelow_zero 800) (tb8 (by omega) henv) (tb8 (by omega) hpo) (tb8 (by omega) hf)
      (termBelow_zero 800) (tb8 (by omega) henv)
      (termBelow_impO (termBelow_allO (tb8 (by omega) hx) (termBelow_impO (tb8 (by omega) ha) (tb8 (by omega) hb)))
        (termBelow_impO (termBelow_allO (tb8 (by omega) hx) (tb8 (by omega) ha)) (termBelow_allO (tb8 (by omega) hx) (tb8 (by omega) hb))))
      (tb8 (by omega) hf) (eqRefl _) (eqRefl _) (w hpoEq) (eqRefl _) (w hcl)) hClExp
  have hMemExp := memL_congr (tb8 (by omega) hf) (tb8 (by omega) hG) hfExp (tb8 (by omega) hG) hFEq (eqRefl _) (w hmem)
  have hEo1' := envOk_bindVar (termBelow_nilL 800) (tb8 (by omega) hx) (tb8 (by omega) henv) (w heo)
  have hOkA := closeF_formOk (termBelow_zero 800) (tb8 (by omega) henv1) (tb8 (by omega) ha) (tbV N (by omega)) (termBelow_consL (tb8 (by omega) hx) (termBelow_nilL 800)) hClA' hEo1'
  have hOkNa := closeF_formOk (termBelow_num 800 1) (tb8 (by omega) henv1) (tb8 (by omega) ha) (tbV (N + 1) (by omega)) (termBelow_consL (tb8 (by omega) hx) (termBelow_nilL 800)) hClNa' hEo1'
  have hOkB := closeF_formOk (termBelow_zero 800) (tb8 (by omega) henv1) (tb8 (by omega) hb) (tbV (N + 2) (by omega)) (termBelow_consL (tb8 (by omega) hx) (termBelow_nilL 800)) hClB' hEo1'
  have hOkNb := closeF_formOk (termBelow_num 800 1) (tb8 (by omega) henv1) (tb8 (by omega) hb) (tbV (N + 3) (by omega)) (termBelow_consL (tb8 (by omega) hx) (termBelow_nilL 800)) hClNb' hEo1'
  have hOkF1 := formOk_ex (termBelow_nilL 800) (tb8 (by omega) hx) (termBelow_andF (tbV N (by omega)) (tbV (N + 3) (by omega)))
    (formOk_and (termBelow_consL (tb8 (by omega) hx) (termBelow_nilL 800)) (tbV N (by omega)) (tbV (N + 3) (by omega)) hOkA hOkNb)
  have hOkF2 := formOk_ex (termBelow_nilL 800) (tb8 (by omega) hx) (tbV (N + 1) (by omega)) hOkNa
  have hOkF3 := formOk_all (termBelow_nilL 800) (tb8 (by omega) hx) (tbV (N + 2) (by omega)) hOkB
  have hOkR1 := formOk_or (termBelow_nilL 800) hF2 hF3 hOkF2 hOkF3
  have hOkExp := formOk_or (termBelow_nilL 800) hF1 hR1 hOkF1 hOkR1
  have hL1 := leTransCtx (le_allO_body x _) (leTransCtx (leRwR _ (eqSymm (w hpoEq)) (le_impO_left _ _)) (w hpoLe))
  have hKaLe := leTransCtx (closeF_rankF_le (termBelow_zero 800) (tb8 (by omega) henv1) (tb8 (by omega) ha) (tbV N (by omega)) (tbV (N + 4) (by omega)) hClA' hRkA) (leTransCtx (le_impO_left _ _) hL1)
  have hKbLe := leTransCtx (closeF_rankF_le (termBelow_zero 800) (tb8 (by omega) henv1) (tb8 (by omega) hb) (tbV (N + 2) (by omega)) (tbV (N + 5) (by omega)) hClB' hRkB) (leTransCtx (le_impO_right _ _) hL1)
  have hMLe := maxN_le_of_le_le hM hKaLe hKbLe
  let G1 := consL F1 Γ; let G2 := consL R1 G1; let G3 := consL F2 G2; let G4 := consL F3 G3
  have hG1 : TermBelow 800 G1 := termBelow_consL hF1 (tb8 (by omega) hG)
  have hG2 : TermBelow 800 G2 := termBelow_consL hR1 hG1
  have hG3 : TermBelow 800 G3 := termBelow_consL hF2 hG2
  have hG4 : TermBelow 800 G4 := termBelow_consL hF3 hG3
  have hLeaf := valid_allLeaf paOracle (tb8 (by omega) hp) (tb8 (by omega) hx) (tbV (N + 2) (by omega))
    (termBelow_tagAllDist (tbV N (by omega)) (tbV (N + 1) (by omega)) (tbV (N + 3) (by omega)))
    hG4 (tbV (N + 7) (by omega)) (tb8 (by omega) hr) (tb8 (by omega) hs)
    (repeatOmegaO_isCNF (termBelow_zeroO 800) (termBelow_add (termBelow_mul (termBelow_num 800 4) (tbV (N + 6) (by omega))) (termBelow_num 800 8)) (tbV (N + 7) (by omega)) isCNF_zero hB8)
    (normLeP_4mul_add_of_cap (tb8 (by omega) hp) (tb8 (by omega) hctx) (tb8 (by omega) hcap) (tbV (N + 6) (by omega)) (tbV (N + 7) (by omega)) (tb8 (by omega) hs) (w hep) (w hcapEq) hB8 hMLe (by omega))
    (memL_head hF3 hG3) hOkF3
    (paOracle_allLeaf_dist (tb8 (by omega) hx) (tbV (N + 2) (by omega)) (tbV N (by omega)) (tbV (N + 1) (by omega)) (tbV (N + 3) (by omega))
      (tbV (N + 4) (by omega)) (tbV (N + 5) (by omega)) (tbV (N + 6) (by omega)) hG4 (tbV (N + 7) (by omega))
      (memL_tail hF1 hF3 hG3 (memL_tail hF1 hF2 hG2 (memL_tail hF1 hR1 hG1 (memL_head hF1 (tb8 (by omega) hG)))))
      (memL_tail hF2 hF3 hG3 (memL_head hF2 hG2))
      hOkA hOkNa hOkNb
      (negF_closeF (tb8 (by omega) henv1) (tb8 (by omega) ha) (tbV N (by omega)) (tbV (N + 1) (by omega)) hClA' hClNa')
      (negF_closeF (tb8 (by omega) henv1) (tb8 (by omega) hb) (tbV (N + 2) (by omega)) (tbV (N + 3) (by omega)) hClB' hClNb')
      hRkA hRkB (maxN_le_left hM) (maxN_le_right hM) hB8)
  let d0 := pAllLeaf x (.var (N + 2)) (tagAllDist (.var N) (.var (N + 1)) (.var (N + 3)))
  let d1 := pOr2 F2 F3 d0; let d2 := pOr1 F2 F3 d1; let d3 := pOr2 F1 R1 d2
  have hd0 : TermBelow 800 d0 := termBelow_tagT 6 (termBelow_pair3T (tb8 (by omega) hx) (tbV (N + 2) (by omega)) (termBelow_tagAllDist (tbV N (by omega)) (tbV (N + 1) (by omega)) (tbV (N + 3) (by omega))))
  have hd1 : TermBelow 800 d1 := termBelow_tagT 2 (termBelow_pair3T hF2 hF3 hd0)
  have hd2 : TermBelow 800 d2 := termBelow_tagT 1 (termBelow_pair3T hF2 hF3 hd1)
  have hd3 : TermBelow 800 d3 := termBelow_tagT 2 (termBelow_pair3T hF1 hR1 hd2)
  have hO1 := valid_or2_4mul (tb8 (by omega) hp) (tb8 (by omega) hctx) (tb8 (by omega) hcap) hF2 hF3 hd0 hG3 (tbV (N + 6) (by omega)) (tbV (N + 7) (by omega)) (tbV (N + 8) (by omega)) (tb8 (by omega) hr) (tb8 (by omega) hs)
    (w hep) (w hcapEq) hMLe (by omega) (by omega) hB8 hB10 (memL_tail hR1 hF2 hG2 (memL_head hR1 hG1)) hOkR1 hLeaf
  have hO2 := valid_or1_4mul (tb8 (by omega) hp) (tb8 (by omega) hctx) (tb8 (by omega) hcap) hF2 hF3 hd1 hG2 (tbV (N + 6) (by omega)) (tbV (N + 8) (by omega)) (tbV (N + 9) (by omega)) (tb8 (by omega) hr) (tb8 (by omega) hs)
    (w hep) (w hcapEq) hMLe (by omega) (by omega) hB10 hB12 (memL_head hR1 hG1) hOkR1 hO1
  have hO3 := valid_or2_4mul (tb8 (by omega) hp) (tb8 (by omega) hctx) (tb8 (by omega) hcap) hF1 hR1 hd2 hG1 (tbV (N + 6) (by omega)) (tbV (N + 9) (by omega)) (tbV (N + 10) (by omega)) (tb8 (by omega) hr) (tb8 (by omega) hs)
    (w hep) (w hcapEq) hMLe (by omega) (by omega) hB12 hB14 (memL_tail hfExp hF1 (tb8 (by omega) hG) hMemExp) hOkExp hO2
  have hO4 := valid_or1_4mul (tb8 (by omega) hp) (tb8 (by omega) hctx) (tb8 (by omega) hcap) hF1 hR1 hd3 (tb8 (by omega) hG) (tbV (N + 6) (by omega)) (tbV (N + 10) (by omega)) (tbV (N + 11) (by omega)) (tb8 (by omega) hr) (tb8 (by omega) hs)
    (w hep) (w hcapEq) hMLe (by omega) (by omega) hB14 hB16 hMemExp hOkExp hO3
  exact stepRes_of_finite (tb8 (by omega) hp) (termBelow_tagT 1 (termBelow_pair3T hF1 hR1 hd3))
    (tb8 (by omega) hG) (termBelow_add (termBelow_mul (termBelow_num 800 4) (tbV (N + 6) (by omega))) (termBelow_num 800 16))
    (tbV (N + 11) (by omega)) (tb8 (by omega) hi) (tb8 (by omega) hα) (tb8 (by omega) hr) (tb8 (by omega) hs)
    hO4 hB16 (w hrepα) (w hnormα)

/-- Case 7 (AllVac): `p_o = impO a (allO x a)` with `NotFreeFO x a`. -/
theorem lazyRow_case7_allVac {Δ : List Form} {N : Nat}
    {p ctx cap rb i env p_o f Γ α r s x a : Term}
    (hN : N + 8 ≤ 800) (hΔ : CtxFreeBelow N Δ)
    (hp : TermBelow N p) (hctx : TermBelow N ctx) (hcap : TermBelow N cap)
    (hi : TermBelow N i) (henv : TermBelow N env) (hpo : TermBelow N p_o)
    (hf : TermBelow N f) (hG : TermBelow N Γ) (hα : TermBelow N α) (hr : TermBelow N r) (hs : TermBelow N s)
    (hx : TermBelow N x) (ha : TermBelow N a)
    (hep : Prov Δ (.eq p (pairT ctx cap))) (hcapEq : Prov Δ (.eq cap (capOf rb))) (hpoLe : Prov Δ (.le p_o rb))
    (heo : Prov Δ (EnvOk nilL env)) (heb : Prov Δ (EnvBound env s))
    (hcl : Prov Δ (CloseF .zero env p_o f)) (hmem : Prov Δ (MemL f Γ))
    (hrepα : Prov Δ (RepeatOmegaO oneO (rowOrdCount i) α)) (hnormα : Prov Δ (NormLeP p α s))
    (hpoEq : Prov Δ (.eq p_o (impO a (allO x a)))) (hnf : Prov Δ (NotFreeFO x a)) (hFA : Prov Δ (IsFormO a)) :
    Prov Δ (StepRes paOracle p Γ α r s) := by
  have hQ : AllFreeBelow N (StepRes paOracle p Γ α r s) := allFreeBelow_stepRes paOracle hp hG hα hr hs
  -- N: a', N+1: na, N+2: k, N+3: 4k+3, N+4: 4k+5, N+5: 4k+7
  refine withCloseFPos (by omega) hΔ hQ henv ha (tb8 (by omega) hs) hFA heb fun hΔ => ?_
  refine withCloseFNeg (by omega) hΔ (allFreeBelow_mono (by omega) hQ) (termBelow_mono (by omega) henv) (termBelow_mono (by omega) ha) (tb8 (by omega) hs) (weakHead hFA) (weakHead heb) fun hΔ => ?_
  refine useH (closeF_formOk (termBelow_zero 800) (tb8 (by omega) henv) (tb8 (by omega) ha) (tbV N (by omega)) (termBelow_nilL 800) (weakHead assumeHead) (weakHead (weakHead heo))) fun hOkA2 => ?_
  refine withRankF (by omega) hΔ (allFreeBelow_mono (by omega) hQ) (termBelow_nilL 800) (tbV N (by omega)) hOkA2 fun hΔ => ?_
  refine withRep0 (by omega) hΔ (allFreeBelow_mono (by omega) hQ) (termBelow_add (termBelow_mul (termBelow_num _ 4) (tbV (N + 2) (by omega))) (termBelow_num _ 3)) fun hΔ => ?_
  refine withRep0 (by omega) hΔ (allFreeBelow_mono (by omega) hQ) (termBelow_add (termBelow_mul (termBelow_num _ 4) (tbV (N + 2) (by omega))) (termBelow_num _ 5)) fun hΔ => ?_
  refine withRep0 (by omega) hΔ (allFreeBelow_mono (by omega) hQ) (termBelow_add (termBelow_mul (termBelow_num _ 4) (tbV (N + 2) (by omega))) (termBelow_num _ 7)) fun _ => ?_
  refine liftG Δ (by intro g hg; repeat (first | exact hg | apply List.mem_cons_of_mem)) fun w => ?_
  refine memG (a := CloseF .zero env a (.var N)) (by simp) fun hClA' => ?_
  refine memG (a := CloseF (.succ .zero) env a (.var (N + 1))) (by simp) fun hClNa => ?_
  refine memG (a := RankF (.var N) (.var (N + 2))) (by simp) fun hRk => ?_
  refine memG (a := RepeatOmegaO zeroO (.add (.mul (.num 4) (.var (N + 2))) (.num 3)) (.var (N + 3))) (by simp) fun hB3 => ?_
  refine memG (a := RepeatOmegaO zeroO (.add (.mul (.num 4) (.var (N + 2))) (.num 5)) (.var (N + 4))) (by simp) fun hB5 => ?_
  refine memG (a := RepeatOmegaO zeroO (.add (.mul (.num 4) (.var (N + 2))) (.num 7)) (.var (N + 5))) (by simp) fun hB7 => ?_
  have hClA1 := closeF_notFreeFO (tb8 (by omega) hx) (tb8 (by omega) ha) (termBelow_zero 800) (tb8 (by omega) henv)
    (termBelow_consL (termBelow_bindVar (tb8 (by omega) hx)) (tb8 (by omega) henv)) (tbV N (by omega))
    (w hnf)
    (envAgreeExcept_symm (tb8 (by omega) hx) (termBelow_consL (termBelow_bindVar (tb8 (by omega) hx)) (tb8 (by omega) henv)) (tb8 (by omega) henv)
      (envAgreeExcept_of_bindVar (tb8 (by omega) hx) (tb8 (by omega) henv)))
    hClA'
  let F2 := allF x (.var N); let fExp := orF (.var (N + 1)) F2
  have hF2 : TermBelow 800 F2 := termBelow_allF (tb8 (by omega) hx) (tbV N (by omega))
  have hfExp : TermBelow 800 fExp := termBelow_orF (tbV (N + 1) (by omega)) hF2
  have hClAll := closeF_all_pos (tb8 (by omega) henv) (tb8 (by omega) hx) (tb8 (by omega) ha) (tbV N (by omega)) hClA1
  have hClExp := closeF_imp_pos (tb8 (by omega) henv) (tb8 (by omega) ha) (termBelow_allO (tb8 (by omega) hx) (tb8 (by omega) ha)) (tbV (N + 1) (by omega)) hF2 hClNa hClAll
  have hFEq := closeF_unique (termBelow_zero 800) (tb8 (by omega) henv) (termBelow_impO (tb8 (by omega) ha) (termBelow_allO (tb8 (by omega) hx) (tb8 (by omega) ha)))
    (tb8 (by omega) hf) hfExp
    (closeF_congr (termBelow_zero 800) (tb8 (by omega) henv) (tb8 (by omega) hpo) (tb8 (by omega) hf)
      (termBelow_zero 800) (tb8 (by omega) henv) (termBelow_impO (tb8 (by omega) ha) (termBelow_allO (tb8 (by omega) hx) (tb8 (by omega) ha))) (tb8 (by omega) hf)
      (eqRefl _) (eqRefl _) (w hpoEq) (eqRefl _) (w hcl)) hClExp
  have hMemExp := memL_congr (tb8 (by omega) hf) (tb8 (by omega) hG) hfExp (tb8 (by omega) hG) hFEq (eqRefl _) (w hmem)
  have hOkNa := closeF_formOk (termBelow_num 800 1) (tb8 (by omega) henv) (tb8 (by omega) ha) (tbV (N + 1) (by omega)) (termBelow_nilL 800) hClNa (w heo)
  have hOkF2 := closeF_formOk (termBelow_zero 800) (tb8 (by omega) henv) (termBelow_allO (tb8 (by omega) hx) (tb8 (by omega) ha)) hF2 (termBelow_nilL 800) hClAll (w heo)
  have hOkExp := formOk_or (termBelow_nilL 800) (tbV (N + 1) (by omega)) hF2 hOkNa hOkF2
  have hKLe := leTransCtx (closeF_rankF_le (termBelow_zero 800) (tb8 (by omega) henv) (tb8 (by omega) ha) (tbV N (by omega)) (tbV (N + 2) (by omega)) hClA' hRk)
    (leTransCtx (leRwR _ (eqSymm (w hpoEq)) (le_impO_left _ _)) (w hpoLe))
  let G1 := consL (.var (N + 1)) Γ; let G2 := consL F2 G1
  have hG1 : TermBelow 800 G1 := termBelow_consL (tbV (N + 1) (by omega)) (tb8 (by omega) hG)
  have hG2 : TermBelow 800 G2 := termBelow_consL hF2 hG1
  have hLeaf := valid_allLeaf paOracle (tb8 (by omega) hp) (tb8 (by omega) hx) (tbV N (by omega))
    (termBelow_tagAllVac (tb8 (by omega) henv) (tb8 (by omega) ha))
    hG2 (tbV (N + 3) (by omega)) (tb8 (by omega) hr) (tb8 (by omega) hs)
    (repeatOmegaO_isCNF (termBelow_zeroO 800) (termBelow_add (termBelow_mul (termBelow_num 800 4) (tbV (N + 2) (by omega))) (termBelow_num 800 3)) (tbV (N + 3) (by omega)) isCNF_zero hB3)
    (normLeP_4mul_add_of_cap (tb8 (by omega) hp) (tb8 (by omega) hctx) (tb8 (by omega) hcap) (tbV (N + 2) (by omega)) (tbV (N + 3) (by omega)) (tb8 (by omega) hs) (w hep) (w hcapEq) hB3 hKLe (by omega))
    (memL_head hF2 hG1) hOkF2
    (paOracle_allLeaf_vac (tb8 (by omega) henv) (tb8 (by omega) ha) (tb8 (by omega) hx) (tbV N (by omega)) (tbV (N + 1) (by omega)) (tbV (N + 2) (by omega)) hG2 (tbV (N + 3) (by omega))
      (w heo) (w hnf) hClA' hClNa (memL_tail (tbV (N + 1) (by omega)) hF2 hG1 (memL_head (tbV (N + 1) (by omega)) (tb8 (by omega) hG))) hRk hB3)
  let d0 := pAllLeaf x (.var N) (tagAllVac env a); let d1 := pOr2 (.var (N + 1)) F2 d0
  have hd0 : TermBelow 800 d0 := termBelow_tagT 6 (termBelow_pair3T (tb8 (by omega) hx) (tbV N (by omega)) (termBelow_tagAllVac (tb8 (by omega) henv) (tb8 (by omega) ha)))
  have hd1 : TermBelow 800 d1 := termBelow_tagT 2 (termBelow_pair3T (tbV (N + 1) (by omega)) hF2 hd0)
  have hO1 := valid_or2_4mul (tb8 (by omega) hp) (tb8 (by omega) hctx) (tb8 (by omega) hcap) (tbV (N + 1) (by omega)) hF2 hd0 hG1 (tbV (N + 2) (by omega)) (tbV (N + 3) (by omega)) (tbV (N + 4) (by omega)) (tb8 (by omega) hr) (tb8 (by omega) hs)
    (w hep) (w hcapEq) hKLe (by omega) (by omega) hB3 hB5 (memL_tail hfExp (tbV (N + 1) (by omega)) (tb8 (by omega) hG) hMemExp) hOkExp hLeaf
  have hO2 := valid_or1_4mul (tb8 (by omega) hp) (tb8 (by omega) hctx) (tb8 (by omega) hcap) (tbV (N + 1) (by omega)) hF2 hd1 (tb8 (by omega) hG) (tbV (N + 2) (by omega)) (tbV (N + 4) (by omega)) (tbV (N + 5) (by omega)) (tb8 (by omega) hr) (tb8 (by omega) hs)
    (w hep) (w hcapEq) hKLe (by omega) (by omega) hB5 hB7 hMemExp hOkExp hO1
  exact stepRes_of_finite (tb8 (by omega) hp) (termBelow_tagT 1 (termBelow_pair3T (tbV (N + 1) (by omega)) hF2 hd1))
    (tb8 (by omega) hG) (termBelow_add (termBelow_mul (termBelow_num 800 4) (tbV (N + 2) (by omega))) (termBelow_num 800 7))
    (tbV (N + 5) (by omega)) (tb8 (by omega) hi) (tb8 (by omega) hα) (tb8 (by omega) hr) (tb8 (by omega) hs)
    hO2 hB7 (w hrepα) (w hnormα)

/-- Case 8 (UI): `p_o = impO (allO x a) q`, `SafeSubstO x w a`, `SubstFO x w a q`, `w ≤ rb`. -/
theorem lazyRow_case8_ui {Δ : List Form} {N : Nat}
    {p ctx cap rb i env p_o f Γ α r s x w a q : Term}
    (hN : N + 12 ≤ 800) (hΔ : CtxFreeBelow N Δ)
    (hp : TermBelow N p) (hctx : TermBelow N ctx) (hcap : TermBelow N cap)
    (hi : TermBelow N i) (henv : TermBelow N env) (hpo : TermBelow N p_o)
    (hf : TermBelow N f) (hG : TermBelow N Γ) (hα : TermBelow N α) (hr : TermBelow N r) (hs : TermBelow N s)
    (hx : TermBelow N x) (hw : TermBelow N w) (ha : TermBelow N a) (hq : TermBelow N q)
    (hep : Prov Δ (.eq p (pairT ctx cap))) (hcapEq : Prov Δ (.eq cap (capOf rb))) (hpoLe : Prov Δ (.le p_o rb))
    (heo : Prov Δ (EnvOk nilL env)) (heb : Prov Δ (EnvBound env s))
    (hcl : Prov Δ (CloseF .zero env p_o f)) (hmem : Prov Δ (MemL f Γ))
    (hrepα : Prov Δ (RepeatOmegaO oneO (rowOrdCount i) α)) (hnormα : Prov Δ (NormLeP p α s))
    (hpoEq : Prov Δ (.eq p_o (impO (allO x a) q))) (hSS : Prov Δ (SafeSubstO x w a)) (hSF : Prov Δ (SubstFO x w a q))
    (hTW : Prov Δ (IsTermO w)) (hFA : Prov Δ (IsFormO a)) (hFQ : Prov Δ (IsFormO q)) (hwLe : Prov Δ (.le w rb)) :
    Prov Δ (StepRes paOracle p Γ α r s) := by
  have hQ : AllFreeBelow N (StepRes paOracle p Γ α r s) := allFreeBelow_stepRes paOracle hp hG hα hr hs
  let env1 := consL (bindVar x) env
  have henv1 : TermBelow N env1 := termBelow_consL (termBelow_bindVar hx) henv
  -- N: na', N+1: q', N+2: nq', N+3: n, N+4: an, N+5: k, N+6..N+9: 4k+2,4,6,8
  refine withCloseFNeg (by omega) hΔ hQ henv1 ha (tb8 (by omega) hs) hFA (envBound_bindVar (tb8 (by omega) hx) (tb8 (by omega) henv) (tb8 (by omega) hs) heb) fun hΔ => ?_
  refine withCloseFPos (by omega) hΔ (allFreeBelow_mono (by omega) hQ) (termBelow_mono (by omega) henv) (termBelow_mono (by omega) hq) (tb8 (by omega) hs) (weakHead hFQ) (weakHead heb) fun hΔ => ?_
  refine withCloseFNeg (by omega) hΔ (allFreeBelow_mono (by omega) hQ) (termBelow_mono (by omega) henv) (termBelow_mono (by omega) hq) (tb8 (by omega) hs) (weakHead (weakHead hFQ)) (weakHead (weakHead heb)) fun hΔ => ?_
  refine withCloseTConst (by omega) hΔ (allFreeBelow_mono (by omega) hQ) (termBelow_mono (by omega) henv) (termBelow_mono (by omega) hw) (tb8 (by omega) hs)
    (weakHead (weakHead (weakHead hTW))) (weakHead (weakHead (weakHead heo))) (weakHead (weakHead (weakHead heb))) fun hΔ => ?_
  refine liftG Δ (by intro g hg; repeat (first | exact hg | apply List.mem_cons_of_mem)) fun w4 => ?_
  refine useH (closeF_formOk (termBelow_num 800 1) (tb8 (by omega) henv1) (tb8 (by omega) ha) (tbV N (by omega))
    (termBelow_consL (tb8 (by omega) hx) (termBelow_nilL 800)) (assume (by simp [Term.num]))
    (envOk_bindVar (termBelow_nilL 800) (tb8 (by omega) hx) (tb8 (by omega) henv) (w4 heo))) fun hOkNa'4 => ?_
  refine withInstF (by omega) hΔ (allFreeBelow_mono (by omega) hQ) (termBelow_consL (tb8 (by omega) hx) (termBelow_nilL 800))
    (tbV N (by omega)) (termBelow_mono (by omega) hx) (tbV (N + 3) (by omega)) hOkNa'4 fun hΔ => ?_
  refine useH (closeF_formOk (termBelow_zero 800) (tb8 (by omega) henv) (tb8 (by omega) hq) (tbV (N + 1) (by omega)) (termBelow_nilL 800)
    (assume (by simp)) (weakHead (w4 heo))) fun hOkQ5 => ?_
  refine withRankF (by omega) hΔ (allFreeBelow_mono (by omega) hQ) (termBelow_nilL 800) (tbV (N + 1) (by omega)) hOkQ5 fun hΔ => ?_
  refine withRep0 (by omega) hΔ (allFreeBelow_mono (by omega) hQ) (termBelow_add (termBelow_mul (termBelow_num _ 4) (tbV (N + 5) (by omega))) (termBelow_num _ 2)) fun hΔ => ?_
  refine withRep0 (by omega) hΔ (allFreeBelow_mono (by omega) hQ) (termBelow_add (termBelow_mul (termBelow_num _ 4) (tbV (N + 5) (by omega))) (termBelow_num _ 4)) fun hΔ => ?_
  refine withRep0 (by omega) hΔ (allFreeBelow_mono (by omega) hQ) (termBelow_add (termBelow_mul (termBelow_num _ 4) (tbV (N + 5) (by omega))) (termBelow_num _ 6)) fun hΔ => ?_
  refine withRep0 (by omega) hΔ (allFreeBelow_mono (by omega) hQ) (termBelow_add (termBelow_mul (termBelow_num _ 4) (tbV (N + 5) (by omega))) (termBelow_num _ 8)) fun _ => ?_
  refine liftG Δ (by intro g hg; repeat (first | exact hg | apply List.mem_cons_of_mem)) fun wl => ?_
  refine memG (a := CloseF (.succ .zero) env1 a (.var N)) (by simp) fun hClNa' => ?_
  refine memG (a := CloseF .zero env q (.var (N + 1))) (by simp) fun hClQ' => ?_
  refine memG (a := CloseF (.succ .zero) env q (.var (N + 2))) (by simp) fun hClNq' => ?_
  refine memG (a := CloseT env w (constF (.var (N + 3)))) (by simp) fun hCtW => ?_
  refine memG (a := InstF x (.var (N + 3)) (.var N) (.var (N + 4))) (by simp) fun hInst => ?_
  refine memG (a := RankF (.var (N + 1)) (.var (N + 5))) (by simp) fun hRkQ => ?_
  refine memG (a := RepeatOmegaO zeroO (.add (.mul (.num 4) (.var (N + 5))) (.num 2)) (.var (N + 6))) (by simp) fun hB2 => ?_
  refine memG (a := RepeatOmegaO zeroO (.add (.mul (.num 4) (.var (N + 5))) (.num 4)) (.var (N + 7))) (by simp) fun hB4 => ?_
  refine memG (a := RepeatOmegaO zeroO (.add (.mul (.num 4) (.var (N + 5))) (.num 6)) (.var (N + 8))) (by simp) fun hB6 => ?_
  refine memG (a := RepeatOmegaO zeroO (.add (.mul (.num 4) (.var (N + 5))) (.num 8)) (.var (N + 9))) (by simp) fun hB8 => ?_
  have hClAn := instF_closeF (termBelow_num 800 1) (tb8 (by omega) hx) (tb8 (by omega) henv) (tbV (N + 3) (by omega))
    (tb8 (by omega) ha) (tbV N (by omega)) (tbV (N + 4) (by omega)) hClNa' hInst
  have hClNq1 := impE (andER (closeF_substFO (tb8 (by omega) hx) (tb8 (by omega) hw) (tb8 (by omega) ha) (tb8 (by omega) hq)
    (termBelow_num 800 1) (tb8 (by omega) henv) (tbV (N + 3) (by omega)) (tbV (N + 2) (by omega)) (wl hSF) (wl hSS) hCtW)) hClNq'
  have hAnEq := closeF_unique (termBelow_num 800 1) (termBelow_consL (termBelow_bindVal (tb8 (by omega) hx) (tbV (N + 3) (by omega))) (tb8 (by omega) henv))
    (tb8 (by omega) ha) (tbV (N + 4) (by omega)) (tbV (N + 2) (by omega)) hClAn hClNq1
  have hInstNq := instF_congr (tb8 (by omega) hx) (tbV (N + 3) (by omega)) (tbV N (by omega)) (tbV (N + 4) (by omega))
    (tb8 (by omega) hx) (tbV (N + 3) (by omega)) (tbV N (by omega)) (tbV (N + 2) (by omega)) (eqRefl _) (eqRefl _) (eqRefl _) hAnEq hInst
  have hWLeCap := leTransCtx (wl hwLe) (leRwR _ (eqSymm (wl hcapEq)) (rb_le_capOf rb))
  have hWb := withinBoundP_congr (termBelow_pairT (tb8 (by omega) hctx) (tb8 (by omega) hcap)) (tb8 (by omega) hs) (tbV (N + 3) (by omega))
    (tb8 (by omega) hp) (tb8 (by omega) hs) (tbV (N + 3) (by omega)) (eqSymm (wl hep)) (eqRefl _) (eqRefl _)
    (withinBoundP_of_closeT (tb8 (by omega) hctx) (tb8 (by omega) hcap) (tb8 (by omega) henv) (tb8 (by omega) hw)
      (tb8 (by omega) hs) (tbV (N + 3) (by omega)) (wl heb) hCtW hWLeCap)
  let F1 := exF x (.var N); let fExp := orF F1 (.var (N + 1))
  have hF1 : TermBelow 800 F1 := termBelow_exF (tb8 (by omega) hx) (tbV N (by omega))
  have hfExp : TermBelow 800 fExp := termBelow_orF hF1 (tbV (N + 1) (by omega))
  have hClEx := closeF_all_neg (tb8 (by omega) henv) (tb8 (by omega) hx) (tb8 (by omega) ha) (tbV N (by omega)) hClNa'
  have hClExp := closeF_imp_pos (tb8 (by omega) henv) (termBelow_allO (tb8 (by omega) hx) (tb8 (by omega) ha)) (tb8 (by omega) hq) hF1 (tbV (N + 1) (by omega)) hClEx hClQ'
  have hFEq := closeF_unique (termBelow_zero 800) (tb8 (by omega) henv) (termBelow_impO (termBelow_allO (tb8 (by omega) hx) (tb8 (by omega) ha)) (tb8 (by omega) hq))
    (tb8 (by omega) hf) hfExp
    (closeF_congr (termBelow_zero 800) (tb8 (by omega) henv) (tb8 (by omega) hpo) (tb8 (by omega) hf)
      (termBelow_zero 800) (tb8 (by omega) henv) (termBelow_impO (termBelow_allO (tb8 (by omega) hx) (tb8 (by omega) ha)) (tb8 (by omega) hq)) (tb8 (by omega) hf)
      (eqRefl _) (eqRefl _) (wl hpoEq) (eqRefl _) (wl hcl)) hClExp
  have hMemExp := memL_congr (tb8 (by omega) hf) (tb8 (by omega) hG) hfExp (tb8 (by omega) hG) hFEq (eqRefl _) (wl hmem)
  have hOkF1 := closeF_formOk (termBelow_num 800 1) (tb8 (by omega) henv) (termBelow_allO (tb8 (by omega) hx) (tb8 (by omega) ha)) hF1 (termBelow_nilL 800) hClEx (wl heo)
  have hOkQ := closeF_formOk (termBelow_zero 800) (tb8 (by omega) henv) (tb8 (by omega) hq) (tbV (N + 1) (by omega)) (termBelow_nilL 800) hClQ' (wl heo)
  have hOkExp := formOk_or (termBelow_nilL 800) hF1 (tbV (N + 1) (by omega)) hOkF1 hOkQ
  have hKLe := leTransCtx (closeF_rankF_le (termBelow_zero 800) (tb8 (by omega) henv) (tb8 (by omega) hq) (tbV (N + 1) (by omega)) (tbV (N + 5) (by omega)) hClQ' hRkQ)
    (leTransCtx (leRwR _ (eqSymm (wl hpoEq)) (le_impO_right _ _)) (wl hpoLe))
  let G1 := consL F1 Γ; let G2 := consL (.var (N + 1)) G1; let G3 := consL (.var (N + 2)) G2
  have hG1 : TermBelow 800 G1 := termBelow_consL hF1 (tb8 (by omega) hG)
  have hG2 : TermBelow 800 G2 := termBelow_consL (tbV (N + 1) (by omega)) hG1
  have hG3 : TermBelow 800 G3 := termBelow_consL (tbV (N + 2) (by omega)) hG2
  have hVId := valid_lazyId_at (tb8 (by omega) hp) (tbV (N + 1) (by omega)) (tbV (N + 2) (by omega)) (tbV (N + 5) (by omega)) hG3 (tbV (N + 6) (by omega)) (tb8 (by omega) hr) (tb8 (by omega) hs)
    (normLeP_4mul_add_of_cap (tb8 (by omega) hp) (tb8 (by omega) hctx) (tb8 (by omega) hcap) (tbV (N + 5) (by omega)) (tbV (N + 6) (by omega)) (tb8 (by omega) hs) (wl hep) (wl hcapEq) hB2 hKLe (by omega))
    hOkQ (negF_closeF (tb8 (by omega) henv) (tb8 (by omega) hq) (tbV (N + 1) (by omega)) (tbV (N + 2) (by omega)) hClQ' hClNq')
    (memL_tail (tbV (N + 1) (by omega)) (tbV (N + 2) (by omega)) hG2 (memL_head (tbV (N + 1) (by omega)) hG1)) (memL_head (tbV (N + 2) (by omega)) hG2) hRkQ hB2
  have hVEx := valid_ex paOracle (tb8 (by omega) hp) (tb8 (by omega) hx) (tbV N (by omega)) (tbV (N + 3) (by omega))
    (termBelow_tagT 7 (termBelow_tagLazyId (tbV (N + 1) (by omega)))) hG2 (tbV (N + 7) (by omega)) (tbV (N + 6) (by omega)) (tbV (N + 2) (by omega)) (tb8 (by omega) hr) (tb8 (by omega) hs)
    (repeatOmegaO_isCNF (termBelow_zeroO 800) (termBelow_add (termBelow_mul (termBelow_num 800 4) (tbV (N + 5) (by omega))) (termBelow_num 800 4)) (tbV (N + 7) (by omega)) isCNF_zero hB4)
    (normLeP_4mul_add_of_cap (tb8 (by omega) hp) (tb8 (by omega) hctx) (tb8 (by omega) hcap) (tbV (N + 5) (by omega)) (tbV (N + 7) (by omega)) (tb8 (by omega) hs) (wl hep) (wl hcapEq) hB4 hKLe (by omega))
    (memL_tail hF1 (tbV (N + 1) (by omega)) hG1 (memL_head hF1 (tb8 (by omega) hG))) hOkF1 hWb hInstNq
    (addOneLt_4mul (tbV (N + 5) (by omega)) (tbV (N + 6) (by omega)) (tbV (N + 7) (by omega)) (by omega) hB2 hB4) hVId
  let d0 := pEx x (.var N) (.var (N + 3)) (pLazy (tagLazyId (.var (N + 1))))
  let d1 := pOr2 F1 (.var (N + 1)) d0
  have hd0 : TermBelow 800 d0 := termBelow_tagT 4 (termBelow_pair4T (tb8 (by omega) hx) (tbV N (by omega)) (tbV (N + 3) (by omega)) (termBelow_tagT 7 (termBelow_tagLazyId (tbV (N + 1) (by omega)))))
  have hd1 : TermBelow 800 d1 := termBelow_tagT 2 (termBelow_pair3T hF1 (tbV (N + 1) (by omega)) hd0)
  have hO1 := valid_or2_4mul (tb8 (by omega) hp) (tb8 (by omega) hctx) (tb8 (by omega) hcap) hF1 (tbV (N + 1) (by omega)) hd0 hG1 (tbV (N + 5) (by omega)) (tbV (N + 7) (by omega)) (tbV (N + 8) (by omega)) (tb8 (by omega) hr) (tb8 (by omega) hs)
    (wl hep) (wl hcapEq) hKLe (by omega) (by omega) hB4 hB6 (memL_tail hfExp hF1 (tb8 (by omega) hG) hMemExp) hOkExp hVEx
  have hO2 := valid_or1_4mul (tb8 (by omega) hp) (tb8 (by omega) hctx) (tb8 (by omega) hcap) hF1 (tbV (N + 1) (by omega)) hd1 (tb8 (by omega) hG) (tbV (N + 5) (by omega)) (tbV (N + 8) (by omega)) (tbV (N + 9) (by omega)) (tb8 (by omega) hr) (tb8 (by omega) hs)
    (wl hep) (wl hcapEq) hKLe (by omega) (by omega) hB6 hB8 hMemExp hOkExp hO1
  exact stepRes_of_finite (tb8 (by omega) hp) (termBelow_tagT 1 (termBelow_pair3T hF1 (tbV (N + 1) (by omega)) hd1))
    (tb8 (by omega) hG) (termBelow_add (termBelow_mul (termBelow_num 800 4) (tbV (N + 5) (by omega))) (termBelow_num 800 8))
    (tbV (N + 9) (by omega)) (tb8 (by omega) hi) (tb8 (by omega) hα) (tb8 (by omega) hr) (tb8 (by omega) hs)
    hO2 hB8 (wl hrepα) (wl hnormα)

/-- Case 9 (EqRefl): `p_o = eqnO t t`. -/
theorem lazyRow_case9_eqRefl {Δ : List Form} {N : Nat}
    {p ctx cap rb i env p_o f Γ α r s t : Term}
    (hN : N + 2 ≤ 800) (hΔ : CtxFreeBelow N Δ)
    (hp : TermBelow N p) (hctx : TermBelow N ctx) (hcap : TermBelow N cap)
    (hi : TermBelow N i) (henv : TermBelow N env) (hpo : TermBelow N p_o)
    (hf : TermBelow N f) (hG : TermBelow N Γ) (hα : TermBelow N α) (hr : TermBelow N r) (hs : TermBelow N s)
    (ht : TermBelow N t)
    (hep : Prov Δ (.eq p (pairT ctx cap))) (hcapEq : Prov Δ (.eq cap (capOf rb)))
    (heo : Prov Δ (EnvOk nilL env)) (heb : Prov Δ (EnvBound env s))
    (hcl : Prov Δ (CloseF .zero env p_o f)) (hmem : Prov Δ (MemL f Γ))
    (hrepα : Prov Δ (RepeatOmegaO oneO (rowOrdCount i) α)) (hnormα : Prov Δ (NormLeP p α s))
    (hpoEq : Prov Δ (.eq p_o (eqnO t t))) (hT : Prov Δ (IsTermO t)) :
    Prov Δ (StepRes paOracle p Γ α r s) := by
  have hQ : AllFreeBelow N (StepRes paOracle p Γ α r s) := allFreeBelow_stepRes paOracle hp hG hα hr hs
  refine withCloseTConst (by omega) hΔ hQ henv ht (tb8 (by omega) hs) hT heo heb fun _ => ?_
  refine useH assumeHead fun hCt => ?_
  have hClTrue := closeF_eqn_pos (tb8 (by omega) henv) (tb8 (by omega) ht) (tb8 (by omega) ht)
    (termBelow_constF (tbV N (by omega))) (termBelow_constF (tbV N (by omega))) (termBelow_trueF 800)
    hCt hCt (foldBinR_const_pos 2 false false (tbV N (by omega)) (tbV N (by omega)) (eqRefl (.var N)))
  have hFEq := closeF_unique (termBelow_zero 800) (tb8 (by omega) henv) (termBelow_eqnO (tb8 (by omega) ht) (tb8 (by omega) ht))
    (tb8 (by omega) hf) (termBelow_trueF 800)
    (closeF_congr (termBelow_zero 800) (tb8 (by omega) henv) (tb8 (by omega) hpo) (tb8 (by omega) hf)
      (termBelow_zero 800) (tb8 (by omega) henv) (termBelow_eqnO (tb8 (by omega) ht) (tb8 (by omega) ht)) (tb8 (by omega) hf)
      (eqRefl _) (eqRefl _) (weakHead hpoEq) (eqRefl _) (weakHead hcl)) hClTrue
  have hV := valid_true paOracle (tb8 (by omega) hp) (tb8 (by omega) hG) (termBelow_finiteNum 800 0) (tb8 (by omega) hr) (tb8 (by omega) hs)
    (isCNF_finiteNum 0)
    (normLeP_finiteNum_of_cap (tb8 (by omega) hp) (tb8 (by omega) hctx) (tb8 (by omega) hcap) (tb8 (by omega) hs) (weakHead hep) (weakHead hcapEq) (by omega))
    (memL_congr (tb8 (by omega) hf) (tb8 (by omega) hG) (termBelow_trueF 800) (tb8 (by omega) hG) hFEq (eqRefl _) (weakHead hmem))
  exact stepRes_of_finiteNum (tb8 (by omega) hp) (termBelow_tagT 0 (termBelow_zero 800)) (tb8 (by omega) hG)
    (tb8 (by omega) hi) (tb8 (by omega) hα) (tb8 (by omega) hr) (tb8 (by omega) hs) hV (weakHead hrepα) (weakHead hnormα)

/-- Case 10 (EqSubst): `p_o = impO (eqnO t1 t2) (impO q1 q2)`. -/
theorem lazyRow_case10_eqSubst {Δ : List Form} {N : Nat}
    {p ctx cap rb i env p_o f Γ α r s x t1 t2 a q1 q2 : Term}
    (hN : N + 12 ≤ 800) (hΔ : CtxFreeBelow N Δ)
    (hp : TermBelow N p) (hctx : TermBelow N ctx) (hcap : TermBelow N cap)
    (hi : TermBelow N i) (henv : TermBelow N env) (hpo : TermBelow N p_o)
    (hf : TermBelow N f) (hG : TermBelow N Γ) (hα : TermBelow N α) (hr : TermBelow N r) (hs : TermBelow N s)
    (hx : TermBelow N x) (ht1 : TermBelow N t1) (ht2 : TermBelow N t2)
    (ha : TermBelow N a) (hq1 : TermBelow N q1) (hq2 : TermBelow N q2)
    (hep : Prov Δ (.eq p (pairT ctx cap))) (hcapEq : Prov Δ (.eq cap (capOf rb))) (hpoLe : Prov Δ (.le p_o rb))
    (heo : Prov Δ (EnvOk nilL env)) (heb : Prov Δ (EnvBound env s))
    (hcl : Prov Δ (CloseF .zero env p_o f)) (hmem : Prov Δ (MemL f Γ))
    (hrepα : Prov Δ (RepeatOmegaO oneO (rowOrdCount i) α)) (hnormα : Prov Δ (NormLeP p α s))
    (hpoEq : Prov Δ (.eq p_o (impO (eqnO t1 t2) (impO q1 q2))))
    (hSS1 : Prov Δ (SafeSubstO x t1 a)) (hSS2 : Prov Δ (SafeSubstO x t2 a))
    (hSF1 : Prov Δ (SubstFO x t1 a q1)) (hSF2 : Prov Δ (SubstFO x t2 a q2))
    (hT1 : Prov Δ (IsTermO t1)) (hT2 : Prov Δ (IsTermO t2)) (hFQ1 : Prov Δ (IsFormO q1)) (hFQ2 : Prov Δ (IsFormO q2)) :
    Prov Δ (StepRes paOracle p Γ α r s) := by
  have hQ : AllFreeBelow N (StepRes paOracle p Γ α r s) := allFreeBelow_stepRes paOracle hp hG hα hr hs
  -- N: m1, N+1: m2, N+2: nq1, N+3: q2', N+4: k, N+5..N+8: 4k+2,4,6,8
  refine withCloseTConst (by omega) hΔ hQ henv ht1 (tb8 (by omega) hs) hT1 heo heb fun hΔ => ?_
  refine withCloseTConst (by omega) hΔ (allFreeBelow_mono (by omega) hQ) (termBelow_mono (by omega) henv) (termBelow_mono (by omega) ht2) (tb8 (by omega) hs) (weakHead hT2) (weakHead heo) (weakHead heb) fun hΔ => ?_
  refine withCloseFNeg (by omega) hΔ (allFreeBelow_mono (by omega) hQ) (termBelow_mono (by omega) henv) (termBelow_mono (by omega) hq1) (tb8 (by omega) hs) (weakHead (weakHead hFQ1)) (weakHead (weakHead heb)) fun hΔ => ?_
  refine withCloseFPos (by omega) hΔ (allFreeBelow_mono (by omega) hQ) (termBelow_mono (by omega) henv) (termBelow_mono (by omega) hq2) (tb8 (by omega) hs) (weakHead (weakHead (weakHead hFQ2))) (weakHead (weakHead (weakHead heb))) fun hΔ => ?_
  refine useH (closeF_formOk (termBelow_zero 800) (tb8 (by omega) henv) (tb8 (by omega) hq2) (tbV (N + 3) (by omega)) (termBelow_nilL 800) assumeHead (weakHead (weakHead (weakHead (weakHead heo))))) fun hOkQ2_4 => ?_
  refine withRankF (by omega) hΔ (allFreeBelow_mono (by omega) hQ) (termBelow_nilL 800) (tbV (N + 3) (by omega)) hOkQ2_4 fun hΔ => ?_
  refine withRep0 (by omega) hΔ (allFreeBelow_mono (by omega) hQ) (termBelow_add (termBelow_mul (termBelow_num _ 4) (tbV (N + 4) (by omega))) (termBelow_num _ 2)) fun hΔ => ?_
  refine withRep0 (by omega) hΔ (allFreeBelow_mono (by omega) hQ) (termBelow_add (termBelow_mul (termBelow_num _ 4) (tbV (N + 4) (by omega))) (termBelow_num _ 4)) fun hΔ => ?_
  refine withRep0 (by omega) hΔ (allFreeBelow_mono (by omega) hQ) (termBelow_add (termBelow_mul (termBelow_num _ 4) (tbV (N + 4) (by omega))) (termBelow_num _ 6)) fun hΔ => ?_
  refine withRep0 (by omega) hΔ (allFreeBelow_mono (by omega) hQ) (termBelow_add (termBelow_mul (termBelow_num _ 4) (tbV (N + 4) (by omega))) (termBelow_num _ 8)) fun _ => ?_
  refine orE (em (.eq (.var N) (.var (N + 1)))) ?_ ?_
  · -- Branch 1: m1 = m2 → neq = falseF, NegF q2' nq1
    refine liftG Δ (by intro g hg; repeat (first | exact hg | apply List.mem_cons_of_mem)) fun w => ?_
    refine memG (a := Form.eq (.var N) (.var (N + 1))) (by simp) fun hEqM => ?_
    refine memG (a := CloseT env t1 (constF (.var N))) (by simp) fun hCt1 => ?_
    refine memG (a := CloseT env t2 (constF (.var (N + 1)))) (by simp) fun hCt2 => ?_
    refine memG (a := CloseF (.succ .zero) env q1 (.var (N + 2))) (by simp) fun hClNq1 => ?_
    refine memG (a := CloseF .zero env q2 (.var (N + 3))) (by simp) fun hClQ2' => ?_
    refine memG (a := RankF (.var (N + 3)) (.var (N + 4))) (by simp) fun hRk => ?_
    refine memG (a := RepeatOmegaO zeroO (.add (.mul (.num 4) (.var (N + 4))) (.num 2)) (.var (N + 5))) (by simp) fun hB2 => ?_
    refine memG (a := RepeatOmegaO zeroO (.add (.mul (.num 4) (.var (N + 4))) (.num 4)) (.var (N + 6))) (by simp) fun hB4 => ?_
    refine memG (a := RepeatOmegaO zeroO (.add (.mul (.num 4) (.var (N + 4))) (.num 6)) (.var (N + 7))) (by simp) fun hB6 => ?_
    refine memG (a := RepeatOmegaO zeroO (.add (.mul (.num 4) (.var (N + 4))) (.num 8)) (.var (N + 8))) (by simp) fun hB8 => ?_
    let R1 := orF (.var (N + 2)) (.var (N + 3)); let fExp := orF falseF R1
    have hR1 : TermBelow 800 R1 := termBelow_orF (tbV (N + 2) (by omega)) (tbV (N + 3) (by omega))
    have hfExp : TermBelow 800 fExp := termBelow_orF (termBelow_falseF 800) hR1
    have hClEqn := closeF_eqn_neg (tb8 (by omega) henv) (tb8 (by omega) ht1) (tb8 (by omega) ht2)
      (termBelow_constF (tbV N (by omega))) (termBelow_constF (tbV (N + 1) (by omega))) (termBelow_falseF 800)
      hCt1 hCt2 (foldBinR_const_pos 3 false true (tbV N (by omega)) (tbV (N + 1) (by omega)) hEqM)
    have hClExp := closeF_imp_pos (tb8 (by omega) henv) (termBelow_eqnO (tb8 (by omega) ht1) (tb8 (by omega) ht2))
      (termBelow_impO (tb8 (by omega) hq1) (tb8 (by omega) hq2)) (termBelow_falseF 800) hR1 hClEqn
      (closeF_imp_pos (tb8 (by omega) henv) (tb8 (by omega) hq1) (tb8 (by omega) hq2) (tbV (N + 2) (by omega)) (tbV (N + 3) (by omega)) hClNq1 hClQ2')
    have hFEq := closeF_unique (termBelow_zero 800) (tb8 (by omega) henv)
      (termBelow_impO (termBelow_eqnO (tb8 (by omega) ht1) (tb8 (by omega) ht2)) (termBelow_impO (tb8 (by omega) hq1) (tb8 (by omega) hq2)))
      (tb8 (by omega) hf) hfExp
      (closeF_congr (termBelow_zero 800) (tb8 (by omega) henv) (tb8 (by omega) hpo) (tb8 (by omega) hf)
        (termBelow_zero 800) (tb8 (by omega) henv)
        (termBelow_impO (termBelow_eqnO (tb8 (by omega) ht1) (tb8 (by omega) ht2)) (termBelow_impO (tb8 (by omega) hq1) (tb8 (by omega) hq2)))
        (tb8 (by omega) hf) (eqRefl _) (eqRefl _) (w hpoEq) (eqRefl _) (w hcl)) hClExp
    have hMemExp := memL_congr (tb8 (by omega) hf) (tb8 (by omega) hG) hfExp (tb8 (by omega) hG) hFEq (eqRefl _) (w hmem)
    have hCt2' := closeT_congr (tb8 (by omega) henv) (tb8 (by omega) ht2) (termBelow_constF (tbV (N + 1) (by omega)))
      (tb8 (by omega) henv) (tb8 (by omega) ht2) (termBelow_constF (tbV N (by omega)))
      (eqRefl _) (eqRefl _) (tag_congr 0 (eqSymm hEqM)) hCt2
    have hClA1 := impE (andER (closeF_substFO (tb8 (by omega) hx) (tb8 (by omega) ht1) (tb8 (by omega) ha) (tb8 (by omega) hq1)
      (termBelow_num 800 1) (tb8 (by omega) henv) (tbV N (by omega)) (tbV (N + 2) (by omega)) (w hSF1) (w hSS1) hCt1)) hClNq1
    have hClA2 := impE (andER (closeF_substFO (tb8 (by omega) hx) (tb8 (by omega) ht2) (tb8 (by omega) ha) (tb8 (by omega) hq2)
      (termBelow_zero 800) (tb8 (by omega) henv) (tbV N (by omega)) (tbV (N + 3) (by omega)) (w hSF2) (w hSS2) hCt2')) hClQ2'
    have hNeg := negF_closeF (termBelow_consL (termBelow_bindVal (tb8 (by omega) hx) (tbV N (by omega))) (tb8 (by omega) henv))
      (tb8 (by omega) ha) (tbV (N + 3) (by omega)) (tbV (N + 2) (by omega)) hClA2 hClA1
    have hOkNq1 := closeF_formOk (termBelow_num 800 1) (tb8 (by omega) henv) (tb8 (by omega) hq1) (tbV (N + 2) (by omega)) (termBelow_nilL 800) hClNq1 (w heo)
    have hOkQ2 := closeF_formOk (termBelow_zero 800) (tb8 (by omega) henv) (tb8 (by omega) hq2) (tbV (N + 3) (by omega)) (termBelow_nilL 800) hClQ2' (w heo)
    have hOkR1 := formOk_or (termBelow_nilL 800) (tbV (N + 2) (by omega)) (tbV (N + 3) (by omega)) hOkNq1 hOkQ2
    have hOkExp := formOk_or (termBelow_nilL 800) (termBelow_falseF 800) hR1 (formOk_false (termBelow_nilL 800)) hOkR1
    have hKLe := leTransCtx (closeF_rankF_le (termBelow_zero 800) (tb8 (by omega) henv) (tb8 (by omega) hq2) (tbV (N + 3) (by omega)) (tbV (N + 4) (by omega)) hClQ2' hRk)
      (leTransCtx (le_impO_right _ _) (leTransCtx (leRwR _ (eqSymm (w hpoEq)) (le_impO_right _ _)) (w hpoLe)))
    let G1 := consL R1 Γ; let G2 := consL (.var (N + 2)) G1; let G3 := consL (.var (N + 3)) G2
    have hG1 : TermBelow 800 G1 := termBelow_consL hR1 (tb8 (by omega) hG)
    have hG2 : TermBelow 800 G2 := termBelow_consL (tbV (N + 2) (by omega)) hG1
    have hG3 : TermBelow 800 G3 := termBelow_consL (tbV (N + 3) (by omega)) hG2
    have hVId := valid_lazyId_at (tb8 (by omega) hp) (tbV (N + 3) (by omega)) (tbV (N + 2) (by omega)) (tbV (N + 4) (by omega)) hG3 (tbV (N + 5) (by omega)) (tb8 (by omega) hr) (tb8 (by omega) hs)
      (normLeP_4mul_add_of_cap (tb8 (by omega) hp) (tb8 (by omega) hctx) (tb8 (by omega) hcap) (tbV (N + 4) (by omega)) (tbV (N + 5) (by omega)) (tb8 (by omega) hs) (w hep) (w hcapEq) hB2 hKLe (by omega))
      hOkQ2 hNeg (memL_head (tbV (N + 3) (by omega)) hG2) (memL_tail (tbV (N + 2) (by omega)) (tbV (N + 3) (by omega)) hG2 (memL_head (tbV (N + 2) (by omega)) hG1)) hRk hB2
    let d0 := pLazy (tagLazyId (.var (N + 3))); let d1 := pOr2 (.var (N + 2)) (.var (N + 3)) d0; let d2 := pOr1 (.var (N + 2)) (.var (N + 3)) d1
    have hd0 : TermBelow 800 d0 := termBelow_tagT 7 (termBelow_tagLazyId (tbV (N + 3) (by omega)))
    have hd1 : TermBelow 800 d1 := termBelow_tagT 2 (termBelow_pair3T (tbV (N + 2) (by omega)) (tbV (N + 3) (by omega)) hd0)
    have hd2 : TermBelow 800 d2 := termBelow_tagT 1 (termBelow_pair3T (tbV (N + 2) (by omega)) (tbV (N + 3) (by omega)) hd1)
    have hO1 := valid_or2_4mul (tb8 (by omega) hp) (tb8 (by omega) hctx) (tb8 (by omega) hcap) (tbV (N + 2) (by omega)) (tbV (N + 3) (by omega)) hd0 hG2 (tbV (N + 4) (by omega)) (tbV (N + 5) (by omega)) (tbV (N + 6) (by omega)) (tb8 (by omega) hr) (tb8 (by omega) hs)
      (w hep) (w hcapEq) hKLe (by omega) (by omega) hB2 hB4 (memL_tail hR1 (tbV (N + 2) (by omega)) hG1 (memL_head hR1 (tb8 (by omega) hG))) hOkR1 hVId
    have hO2 := valid_or1_4mul (tb8 (by omega) hp) (tb8 (by omega) hctx) (tb8 (by omega) hcap) (tbV (N + 2) (by omega)) (tbV (N + 3) (by omega)) hd1 hG1 (tbV (N + 4) (by omega)) (tbV (N + 6) (by omega)) (tbV (N + 7) (by omega)) (tb8 (by omega) hr) (tb8 (by omega) hs)
      (w hep) (w hcapEq) hKLe (by omega) (by omega) hB4 hB6 (memL_head hR1 (tb8 (by omega) hG)) hOkR1 hO1
    have hO3 := valid_or2_4mul (tb8 (by omega) hp) (tb8 (by omega) hctx) (tb8 (by omega) hcap) (termBelow_falseF 800) hR1 hd2 (tb8 (by omega) hG) (tbV (N + 4) (by omega)) (tbV (N + 7) (by omega)) (tbV (N + 8) (by omega)) (tb8 (by omega) hr) (tb8 (by omega) hs)
      (w hep) (w hcapEq) hKLe (by omega) (by omega) hB6 hB8 hMemExp hOkExp hO2
    exact stepRes_of_finite (tb8 (by omega) hp) (termBelow_tagT 2 (termBelow_pair3T (termBelow_falseF 800) hR1 hd2))
      (tb8 (by omega) hG) (termBelow_add (termBelow_mul (termBelow_num 800 4) (tbV (N + 4) (by omega))) (termBelow_num 800 8))
      (tbV (N + 8) (by omega)) (tb8 (by omega) hi) (tb8 (by omega) hα) (tb8 (by omega) hr) (tb8 (by omega) hs)
      hO3 hB8 (w hrepα) (w hnormα)
  · -- Branch 2: m1 ≠ m2 → neq = trueF → pOr1 + pTrue at finiteNum 2
    refine liftG Δ (by intro g hg; repeat (first | exact hg | apply List.mem_cons_of_mem)) fun w => ?_
    refine memG (a := Form.neg (.eq (.var N) (.var (N + 1)))) (by simp) fun hNeM => ?_
    refine memG (a := CloseT env t1 (constF (.var N))) (by simp) fun hCt1 => ?_
    refine memG (a := CloseT env t2 (constF (.var (N + 1)))) (by simp) fun hCt2 => ?_
    refine memG (a := CloseF (.succ .zero) env q1 (.var (N + 2))) (by simp) fun hClNq1 => ?_
    refine memG (a := CloseF .zero env q2 (.var (N + 3))) (by simp) fun hClQ2' => ?_
    let R1 := orF (.var (N + 2)) (.var (N + 3)); let fExp := orF trueF R1
    have hR1 : TermBelow 800 R1 := termBelow_orF (tbV (N + 2) (by omega)) (tbV (N + 3) (by omega))
    have hfExp : TermBelow 800 fExp := termBelow_orF (termBelow_trueF 800) hR1
    have hClEqn := closeF_eqn_neg (tb8 (by omega) henv) (tb8 (by omega) ht1) (tb8 (by omega) ht2)
      (termBelow_constF (tbV N (by omega))) (termBelow_constF (tbV (N + 1) (by omega))) (termBelow_trueF 800)
      hCt1 hCt2 (foldBinR_const_neg 3 false true (tbV N (by omega)) (tbV (N + 1) (by omega)) hNeM)
    have hClExp := closeF_imp_pos (tb8 (by omega) henv) (termBelow_eqnO (tb8 (by omega) ht1) (tb8 (by omega) ht2))
      (termBelow_impO (tb8 (by omega) hq1) (tb8 (by omega) hq2)) (termBelow_trueF 800) hR1 hClEqn
      (closeF_imp_pos (tb8 (by omega) henv) (tb8 (by omega) hq1) (tb8 (by omega) hq2) (tbV (N + 2) (by omega)) (tbV (N + 3) (by omega)) hClNq1 hClQ2')
    have hFEq := closeF_unique (termBelow_zero 800) (tb8 (by omega) henv)
      (termBelow_impO (termBelow_eqnO (tb8 (by omega) ht1) (tb8 (by omega) ht2)) (termBelow_impO (tb8 (by omega) hq1) (tb8 (by omega) hq2)))
      (tb8 (by omega) hf) hfExp
      (closeF_congr (termBelow_zero 800) (tb8 (by omega) henv) (tb8 (by omega) hpo) (tb8 (by omega) hf)
        (termBelow_zero 800) (tb8 (by omega) henv)
        (termBelow_impO (termBelow_eqnO (tb8 (by omega) ht1) (tb8 (by omega) ht2)) (termBelow_impO (tb8 (by omega) hq1) (tb8 (by omega) hq2)))
        (tb8 (by omega) hf) (eqRefl _) (eqRefl _) (w hpoEq) (eqRefl _) (w hcl)) hClExp
    have hMemExp := memL_congr (tb8 (by omega) hf) (tb8 (by omega) hG) hfExp (tb8 (by omega) hG) hFEq (eqRefl _) (w hmem)
    have hOkR1 := formOk_or (termBelow_nilL 800) (tbV (N + 2) (by omega)) (tbV (N + 3) (by omega))
      (closeF_formOk (termBelow_num 800 1) (tb8 (by omega) henv) (tb8 (by omega) hq1) (tbV (N + 2) (by omega)) (termBelow_nilL 800) hClNq1 (w heo))
      (closeF_formOk (termBelow_zero 800) (tb8 (by omega) henv) (tb8 (by omega) hq2) (tbV (N + 3) (by omega)) (termBelow_nilL 800) hClQ2' (w heo))
    have hV0 := valid_true paOracle (tb8 (by omega) hp) (termBelow_consL (termBelow_trueF 800) (tb8 (by omega) hG))
      (termBelow_finiteNum 800 0) (tb8 (by omega) hr) (tb8 (by omega) hs)
      (isCNF_finiteNum 0)
      (normLeP_finiteNum_of_cap (tb8 (by omega) hp) (tb8 (by omega) hctx) (tb8 (by omega) hcap) (tb8 (by omega) hs) (w hep) (w hcapEq) (by omega))
      (memL_head (termBelow_trueF 800) (tb8 (by omega) hG))
    have hV1 := valid_or1 paOracle (tb8 (by omega) hp) (termBelow_trueF 800) hR1 (termBelow_tagT 0 (termBelow_zero 800))
      (tb8 (by omega) hG) (termBelow_finiteNum 800 2) (termBelow_finiteNum 800 0) (tb8 (by omega) hr) (tb8 (by omega) hs)
      (isCNF_finiteNum 2)
      (normLeP_finiteNum_of_cap (tb8 (by omega) hp) (tb8 (by omega) hctx) (tb8 (by omega) hcap) (tb8 (by omega) hs) (w hep) (w hcapEq) (by omega))
      hMemExp (formOk_or (termBelow_nilL 800) (termBelow_trueF 800) hR1 (formOk_true (termBelow_nilL 800)) hOkR1)
      (addOneLt_finiteNum (m := 0) (n := 2) (by omega)) hV0
    exact stepRes_of_finiteNum (tb8 (by omega) hp) (termBelow_tagT 1 (termBelow_pair3T (termBelow_trueF 800) hR1 (termBelow_tagT 0 (termBelow_zero 800))))
      (tb8 (by omega) hG) (tb8 (by omega) hi) (tb8 (by omega) hα) (tb8 (by omega) hr) (tb8 (by omega) hs)
      hV1 (w hrepα) (w hnormα)

end PAKit.Buchholz

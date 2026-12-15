import PAKit.Horn

/-!
# Cantor Normal Form Ordinals `< ε₀`, Fundamental Sequences, and Hardy Termination in `BeeperPA.Spec.PA`

Shared PA-internal ordinal interface between Half A (`Stair28ToHardy`) and Half B (`BuchholzCutElim` → `HardyToConPA`).
Conventions match `BeeperPA.Ordinal` verbatim:
- `zeroO = 0`, `consO e r = consT e r = pairT (S e) (S r)` (`ω^e + r`), `omegaPowO e = consO e 0`.
- `TauO`: `τ(0) = 0`, `τ(k+1) = ω^{τ(k)}`.
- `FundO`: exact Buchholz–Wainer `BeeperPA.Ordinal.rawFund` with `x + 1` copies (`repeatOmega γ (x + 1)`).
- `HardyStepO (α, x) = (fund α x, if isSucc α then x + 1 else x)`.
- `HaltsIn α x T`: β-coded Hardy trace of length `T` from `(α, x)` to `(0, y)`.
- `H_Hardy`: `∀ n τ, TauO (n + 3) τ → ∃ T, HaltsIn τ n T`.
-/
namespace PAKit.CNF

open BeeperPA.Spec.PA BeeperPA.PAControls
open PAKit.ND PAKit.Code PAKit.Horn

set_option autoImplicit false

/-! ## 1. Pair-Tuple Helpers & Ordinal Terms -/

abbrev pair3T (a b c : Term) : Term := pairT (pairT a b) c

theorem termBelow_pair3T {N : Nat} {a b c : Term}
    (ha : TermBelow N a) (hb : TermBelow N b) (hc : TermBelow N c) :
    TermBelow N (pair3T a b c) :=
  termBelow_pairT (termBelow_pairT ha hb) hc

theorem pair3_inj {Γ : List Form} {a1 b1 c1 a2 b2 c2 : Term}
    (h : Prov Γ (.eq (pair3T a1 b1 c1) (pair3T a2 b2 c2))) :
    Prov Γ (.and (.and (.eq a1 a2) (.eq b1 b2)) (.eq c1 c2)) :=
  andI (pair_inj (pair_injL h)) (pair_injR h)

theorem pair3_congr {Γ : List Form} {a1 b1 c1 a2 b2 c2 : Term}
    (ha : Prov Γ (.eq a1 a2)) (hb : Prov Γ (.eq b1 b2)) (hc : Prov Γ (.eq c1 c2)) :
    Prov Γ (.eq (pair3T a1 b1 c1) (pair3T a2 b2 c2)) :=
  pair_congr (pair_congr ha hb) hc

abbrev zeroO : Term := .zero
abbrev consO (e r : Term) : Term := consT e r
abbrev omegaPowO (e : Term) : Term := consO e zeroO
abbrev oneO : Term := omegaPowO zeroO
abbrev twoO : Term := consO zeroO oneO
abbrev threeO : Term := consO zeroO twoO
abbrev omegaO : Term := omegaPowO oneO
abbrev omega2O : Term := omegaPowO twoO
abbrev omega3O : Term := omegaPowO threeO

theorem termBelow_zeroO (N : Nat) : TermBelow N zeroO := termBelow_zero N
theorem termBelow_consO {N : Nat} {e r : Term} (he : TermBelow N e) (hr : TermBelow N r) :
    TermBelow N (consO e r) := termBelow_consT he hr
theorem termBelow_omegaPowO {N : Nat} {e : Term} (he : TermBelow N e) :
    TermBelow N (omegaPowO e) := termBelow_consO he (termBelow_zeroO N)
theorem termBelow_oneO (N : Nat) : TermBelow N oneO := termBelow_omegaPowO (termBelow_zeroO N)
theorem termBelow_twoO (N : Nat) : TermBelow N twoO := termBelow_consO (termBelow_zeroO N) (termBelow_oneO N)
theorem termBelow_threeO (N : Nat) : TermBelow N threeO := termBelow_consO (termBelow_zeroO N) (termBelow_twoO N)
theorem termBelow_omegaO (N : Nat) : TermBelow N omegaO := termBelow_omegaPowO (termBelow_oneO N)
theorem termBelow_omega2O (N : Nat) : TermBelow N omega2O := termBelow_omegaPowO (termBelow_twoO N)
theorem termBelow_omega3O (N : Nat) : TermBelow N omega3O := termBelow_omegaPowO (termBelow_threeO N)

theorem consO_ne_zero {Γ : List Form} (e r : Term) : Prov Γ (.neg (.eq (consO e r) zeroO)) :=
  cons_ne_zero e r
theorem consO_inj {Γ : List Form} {e1 r1 e2 r2 : Term}
    (h : Prov Γ (.eq (consO e1 r1) (consO e2 r2))) :
    Prov Γ (.and (.eq e1 e2) (.eq r1 r2)) := cons_inj h
theorem consO_head_lt {Γ : List Form} (e r : Term) : Prov Γ (.lt e (consO e r)) :=
  cons_head_lt e r
theorem consO_tail_lt {Γ : List Form} (e r : Term) : Prov Γ (.lt r (consO e r)) :=
  cons_tail_lt e r
theorem consO_congr {Γ : List Form} {e1 r1 e2 r2 : Term}
    (he : Prov Γ (.eq e1 e2)) (hr : Prov Γ (.eq r1 r2)) :
    Prov Γ (.eq (consO e1 r1) (consO e2 r2)) := cons_congr he hr

/-! ## 2. Local Horn-Body Variable Macros & Validity Helpers -/

macro "hv0" : term => `((800 : Nat))
macro "hv1" : term => `((801 : Nat))
macro "hv2" : term => `((802 : Nat))
macro "hv3" : term => `((803 : Nat))
macro "hv4" : term => `((804 : Nat))
macro "hv5" : term => `((805 : Nat))
macro "hv6" : term => `((806 : Nat))
macro "hv7" : term => `((807 : Nat))

theorem valid_term_var {bound : List Nat} {x : Nat} (h : x = hornV ∨ x ∈ bound) :
    ∀ z ∈ (Term.var x).vars, z = hornV ∨ z ∈ bound := by
  intro z hz; simp [Term.vars] at hz; subst hz; exact h
theorem valid_term_zero {bound : List Nat} :
    ∀ z ∈ Term.zero.vars, z = hornV ∨ z ∈ bound := fun _ h => nomatch h
theorem valid_term_succ {bound : List Nat} {t : Term}
    (ht : ∀ z ∈ t.vars, z = hornV ∨ z ∈ bound) :
    ∀ z ∈ (Term.succ t).vars, z = hornV ∨ z ∈ bound := ht
theorem valid_term_pair {bound : List Nat} {a b : Term}
    (ha : ∀ z ∈ a.vars, z = hornV ∨ z ∈ bound)
    (hb : ∀ z ∈ b.vars, z = hornV ∨ z ∈ bound) :
    ∀ z ∈ (pairT a b).vars, z = hornV ∨ z ∈ bound := by
  intro z hz; rcases (pairT_vars a b z).mp hz with h | h; exact ha z h; exact hb z h
theorem valid_term_cons {bound : List Nat} {a b : Term}
    (ha : ∀ z ∈ a.vars, z = hornV ∨ z ∈ bound)
    (hb : ∀ z ∈ b.vars, z = hornV ∨ z ∈ bound) :
    ∀ z ∈ (consO a b).vars, z = hornV ∨ z ∈ bound :=
  valid_term_pair (valid_term_succ ha) (valid_term_succ hb)
theorem valid_term_pair3 {bound : List Nat} {a b c : Term}
    (ha : ∀ z ∈ a.vars, z = hornV ∨ z ∈ bound)
    (hb : ∀ z ∈ b.vars, z = hornV ∨ z ∈ bound)
    (hc : ∀ z ∈ c.vars, z = hornV ∨ z ∈ bound) :
    ∀ z ∈ (pair3T a b c).vars, z = hornV ∨ z ∈ bound :=
  valid_term_pair (valid_term_pair ha hb) hc

theorem valid_pure_eq {bound : List Nat} {a b : Term}
    (ha : ∀ z ∈ a.vars, z = hornV ∨ z ∈ bound)
    (hb : ∀ z ∈ b.vars, z = hornV ∨ z ∈ bound) :
    HornBody.Valid bound (.pure (.eq a b)) :=
  ⟨allBoundIn_eq _ _ _ _, fun z hz => by
    simp only [Form.freeVars, List.mem_append] at hz
    rcases hz with h | h; exact ha z h; exact hb z h⟩

theorem valid_pure_neg {bound : List Nat} {f : Form}
    (hf : HornBody.Valid bound (.pure f)) :
    HornBody.Valid bound (.pure (.neg f)) :=
  ⟨allBoundIn_neg hf.1, hf.2⟩

theorem valid_pure_and {bound : List Nat} {a b : Form}
    (ha : HornBody.Valid bound (.pure a)) (hb : HornBody.Valid bound (.pure b)) :
    HornBody.Valid bound (.pure (.and a b)) :=
  ⟨allBoundIn_and ha.1 hb.1, fun z hz => by
    simp only [Form.and, Form.freeVars, List.mem_append] at hz
    rcases hz with h | h; exact ha.2 z h; exact hb.2 z h⟩

theorem valid_pure_or {bound : List Nat} {a b : Form}
    (ha : HornBody.Valid bound (.pure a)) (hb : HornBody.Valid bound (.pure b)) :
    HornBody.Valid bound (.pure (.or a b)) :=
  ⟨allBoundIn_or ha.1 hb.1, fun z hz => by
    simp only [Form.or, Form.freeVars, List.mem_append] at hz
    rcases hz with h | h; exact ha.2 z h; exact hb.2 z h⟩

theorem valid_pure_horn {bound : List Nat} {body : HornBody} (hv : body.Valid []) {t : Term}
    (ht : ∀ z ∈ t.vars, z = hornV ∨ z ∈ bound) :
    HornBody.Valid bound (.pure (hornDerivable body t)) :=
  ⟨hornDerivable_boundIn hv t, fun z hz => ht z (hornDerivable_freeVars hv t z hz)⟩

/-! ## 3. Stratified Horn Definitions (`IsRawE0`, `CmpO`, `IsCNF`, `AppendO`, `AddO`, `RepeatOmegaO`, `TauO`, `PredSuccO`, `IsSuccO`, `FundO`) -/

/-- Layer 1: Raw binary tree of CNF exponents (`0` or `consO e r`). -/
def rawE0Body : HornBody :=
  .or (.pure (.eq (.var hornV) zeroO))
      (.ex hv0 (.ex hv1 (.and (.pure (.eq (.var hornV) (consO (.var hv0) (.var hv1))))
                              (.and (.req (.var hv0)) (.req (.var hv1))))))

theorem rawE0Body_valid : rawE0Body.Valid [] := by
  refine ⟨valid_pure_eq (valid_term_var (Or.inl rfl)) valid_term_zero, ?_⟩
  refine ⟨by omega, by omega, by simp, by omega, by omega, by simp, ?_, ?_, ?_⟩
  · exact valid_pure_eq (valid_term_var (Or.inl rfl))
      (valid_term_cons (valid_term_var (Or.inr (by simp))) (valid_term_var (Or.inr (by simp))))
  · exact valid_term_var (Or.inr (by simp))
  · exact valid_term_var (Or.inr (by simp))

def IsRawE0 (α : Term) : Form := hornDerivable rawE0Body α

/-- Layer 2: Total trichotomous comparison `CmpO α β r` with `r ∈ {0 (lt), 1 (eq), 2 (gt)}`. -/
def cmpBody : HornBody :=
  .or (.pure (.eq (.var hornV) (pair3T zeroO zeroO (.succ .zero))))
  (.or (.ex hv0 (.ex hv1 (.pure (.eq (.var hornV) (pair3T zeroO (consO (.var hv0) (.var hv1)) .zero)))))
  (.or (.ex hv0 (.ex hv1 (.pure (.eq (.var hornV) (pair3T (consO (.var hv0) (.var hv1)) zeroO (.succ (.succ .zero)))))))
  (.ex hv0 (.ex hv1 (.ex hv2 (.ex hv3 (.ex hv4
    (.and (.pure (.eq (.var hornV) (pair3T (consO (.var hv0) (.var hv1)) (consO (.var hv2) (.var hv3)) (.var hv4))))
      (.or (.and (.pure (.eq (.var hv4) .zero)) (.req (pair3T (.var hv0) (.var hv2) .zero)))
      (.or (.and (.pure (.eq (.var hv4) (.succ (.succ .zero)))) (.req (pair3T (.var hv0) (.var hv2) (.succ (.succ .zero)))))
           (.and (.req (pair3T (.var hv0) (.var hv2) (.succ .zero)))
                 (.req (pair3T (.var hv1) (.var hv3) (.var hv4))))))))))))))

theorem cmpBody_valid : cmpBody.Valid [] := by
  refine ⟨valid_pure_eq (valid_term_var (Or.inl rfl))
    (valid_term_pair3 valid_term_zero valid_term_zero (valid_term_succ valid_term_zero)), ?_⟩
  refine ⟨⟨by omega, by omega, by simp, by omega, by omega, by simp,
    valid_pure_eq (valid_term_var (Or.inl rfl))
      (valid_term_pair3 valid_term_zero
        (valid_term_cons (valid_term_var (Or.inr (by simp))) (valid_term_var (Or.inr (by simp))))
        valid_term_zero)⟩, ?_⟩
  refine ⟨⟨by omega, by omega, by simp, by omega, by omega, by simp,
    valid_pure_eq (valid_term_var (Or.inl rfl))
      (valid_term_pair3
        (valid_term_cons (valid_term_var (Or.inr (by simp))) (valid_term_var (Or.inr (by simp))))
        valid_term_zero (valid_term_succ (valid_term_succ valid_term_zero)))⟩, ?_⟩
  refine ⟨by omega, by omega, by simp, by omega, by omega, by simp,
          by omega, by omega, by simp, by omega, by omega, by simp,
          by omega, by omega, by simp, ?_, ?_⟩
  · exact valid_pure_eq (valid_term_var (Or.inl rfl))
      (valid_term_pair3
        (valid_term_cons (valid_term_var (Or.inr (by simp))) (valid_term_var (Or.inr (by simp))))
        (valid_term_cons (valid_term_var (Or.inr (by simp))) (valid_term_var (Or.inr (by simp))))
        (valid_term_var (Or.inr (by simp))))
  · refine ⟨⟨valid_pure_eq (valid_term_var (Or.inr (by simp))) valid_term_zero,
      valid_term_pair3 (valid_term_var (Or.inr (by simp))) (valid_term_var (Or.inr (by simp))) valid_term_zero⟩,
      ⟨⟨valid_pure_eq (valid_term_var (Or.inr (by simp))) (valid_term_succ (valid_term_succ valid_term_zero)),
        valid_term_pair3 (valid_term_var (Or.inr (by simp))) (valid_term_var (Or.inr (by simp)))
          (valid_term_succ (valid_term_succ valid_term_zero))⟩,
       ⟨valid_term_pair3 (valid_term_var (Or.inr (by simp))) (valid_term_var (Or.inr (by simp)))
          (valid_term_succ valid_term_zero),
        valid_term_pair3 (valid_term_var (Or.inr (by simp))) (valid_term_var (Or.inr (by simp)))
          (valid_term_var (Or.inr (by simp)))⟩⟩⟩

def CmpO (α β r : Term) : Form := hornDerivable cmpBody (pair3T α β r)
abbrev LtO (α β : Term) : Form := CmpO α β .zero
abbrev EqO (α β : Term) : Form := CmpO α β (.succ .zero)
abbrev GtO (α β : Term) : Form := CmpO α β (.succ (.succ .zero))
abbrev LeO (α β : Term) : Form := .or (LtO α β) (.eq α β)

/-- Layer 3: Cantor Normal Form predicate `IsCNF α` (non-increasing exponents). -/
def isCNFBody : HornBody :=
  .or (.pure (.eq (.var hornV) zeroO))
  (.or (.ex hv0 (.and (.pure (.eq (.var hornV) (omegaPowO (.var hv0)))) (.req (.var hv0))))
       (.ex hv0 (.ex hv1 (.ex hv2
         (.and (.pure (.eq (.var hornV) (consO (.var hv0) (consO (.var hv1) (.var hv2)))))
         (.and (.pure (.or (.eq (.var hv0) (.var hv1)) (LtO (.var hv1) (.var hv0))))
         (.and (.req (.var hv0)) (.req (consO (.var hv1) (.var hv2))))))))))

theorem isCNFBody_valid : isCNFBody.Valid [] := by
  refine ⟨valid_pure_eq (valid_term_var (Or.inl rfl)) valid_term_zero, ?_⟩
  refine ⟨⟨by omega, by omega, by simp,
    valid_pure_eq (valid_term_var (Or.inl rfl)) (valid_term_cons (valid_term_var (Or.inr (by simp))) valid_term_zero),
    valid_term_var (Or.inr (by simp))⟩, ?_⟩
  refine ⟨by omega, by omega, by simp, by omega, by omega, by simp, by omega, by omega, by simp,
    valid_pure_eq (valid_term_var (Or.inl rfl))
      (valid_term_cons (valid_term_var (Or.inr (by simp)))
        (valid_term_cons (valid_term_var (Or.inr (by simp))) (valid_term_var (Or.inr (by simp))))),
    valid_pure_or
      (valid_pure_eq (valid_term_var (Or.inr (by simp))) (valid_term_var (Or.inr (by simp))))
      (valid_pure_horn cmpBody_valid
        (valid_term_pair3 (valid_term_var (Or.inr (by simp))) (valid_term_var (Or.inr (by simp))) valid_term_zero)),
    valid_term_var (Or.inr (by simp)),
    valid_term_cons (valid_term_var (Or.inr (by simp))) (valid_term_var (Or.inr (by simp)))⟩

def IsCNF (α : Term) : Form := hornDerivable isCNFBody α

/-- Layer 4a: Raw pair-list append `AppendO ρ β γ`. -/
def appendBody : HornBody :=
  .or (.ex hv0 (.pure (.eq (.var hornV) (pair3T zeroO (.var hv0) (.var hv0)))))
      (.ex hv0 (.ex hv1 (.ex hv2 (.ex hv3
        (.and (.pure (.eq (.var hornV) (pair3T (consO (.var hv0) (.var hv1)) (.var hv2) (consO (.var hv0) (.var hv3)))))
              (.req (pair3T (.var hv1) (.var hv2) (.var hv3))))))))

theorem appendBody_valid : appendBody.Valid [] := by
  refine ⟨⟨by omega, by omega, by simp,
    valid_pure_eq (valid_term_var (Or.inl rfl))
      (valid_term_pair3 valid_term_zero (valid_term_var (Or.inr (by simp))) (valid_term_var (Or.inr (by simp))))⟩, ?_⟩
  refine ⟨by omega, by omega, by simp, by omega, by omega, by simp,
          by omega, by omega, by simp, by omega, by omega, by simp,
    valid_pure_eq (valid_term_var (Or.inl rfl))
      (valid_term_pair3 (valid_term_cons (valid_term_var (Or.inr (by simp))) (valid_term_var (Or.inr (by simp))))
        (valid_term_var (Or.inr (by simp)))
        (valid_term_cons (valid_term_var (Or.inr (by simp))) (valid_term_var (Or.inr (by simp))))),
    valid_term_pair3 (valid_term_var (Or.inr (by simp))) (valid_term_var (Or.inr (by simp))) (valid_term_var (Or.inr (by simp)))⟩

def AppendO (ρ β γ : Term) : Form := hornDerivable appendBody (pair3T ρ β γ)

/-- Layer 4b: Standard left-absorbing CNF ordinal addition `AddO α β γ` (`BeeperPA.Ordinal.rawAdd`). -/
def addBody : HornBody :=
  .or (.ex hv0 (.pure (.eq (.var hornV) (pair3T zeroO (.var hv0) (.var hv0)))))
  (.or (.ex hv0 (.ex hv1 (.pure (.eq (.var hornV) (pair3T (consO (.var hv0) (.var hv1)) zeroO (consO (.var hv0) (.var hv1)))))))
       (.ex hv0 (.ex hv1 (.ex hv2 (.ex hv3 (.ex hv4
         (.and (.pure (.eq (.var hornV) (pair3T (consO (.var hv0) (.var hv1)) (consO (.var hv2) (.var hv3)) (.var hv4))))
           (.or (.and (.pure (LtO (.var hv0) (.var hv2)))
                      (.pure (.eq (.var hv4) (consO (.var hv2) (.var hv3)))))
                (.and (.pure (.or (.eq (.var hv0) (.var hv2)) (LtO (.var hv2) (.var hv0))))
                      (.ex hv5 (.and (.pure (.eq (.var hv4) (consO (.var hv0) (.var hv5))))
                                     (.req (pair3T (.var hv1) (consO (.var hv2) (.var hv3)) (.var hv5))))))))))))))

theorem addBody_valid : addBody.Valid [] := by
  refine ⟨⟨by omega, by omega, by simp,
    valid_pure_eq (valid_term_var (Or.inl rfl))
      (valid_term_pair3 valid_term_zero (valid_term_var (Or.inr (by simp))) (valid_term_var (Or.inr (by simp))))⟩, ?_⟩
  refine ⟨⟨by omega, by omega, by simp, by omega, by omega, by simp,
    valid_pure_eq (valid_term_var (Or.inl rfl))
      (valid_term_pair3 (valid_term_cons (valid_term_var (Or.inr (by simp))) (valid_term_var (Or.inr (by simp))))
        valid_term_zero (valid_term_cons (valid_term_var (Or.inr (by simp))) (valid_term_var (Or.inr (by simp)))))⟩, ?_⟩
  refine ⟨by omega, by omega, by simp, by omega, by omega, by simp,
          by omega, by omega, by simp, by omega, by omega, by simp,
          by omega, by omega, by simp, ?_, ?_⟩
  · exact valid_pure_eq (valid_term_var (Or.inl rfl))
      (valid_term_pair3
        (valid_term_cons (valid_term_var (Or.inr (by simp))) (valid_term_var (Or.inr (by simp))))
        (valid_term_cons (valid_term_var (Or.inr (by simp))) (valid_term_var (Or.inr (by simp))))
        (valid_term_var (Or.inr (by simp))))
  · refine ⟨⟨valid_pure_horn cmpBody_valid
      (valid_term_pair3 (valid_term_var (Or.inr (by simp))) (valid_term_var (Or.inr (by simp))) valid_term_zero),
      valid_pure_eq (valid_term_var (Or.inr (by simp)))
        (valid_term_cons (valid_term_var (Or.inr (by simp))) (valid_term_var (Or.inr (by simp))))⟩,
      ⟨valid_pure_or
        (valid_pure_eq (valid_term_var (Or.inr (by simp))) (valid_term_var (Or.inr (by simp))))
        (valid_pure_horn cmpBody_valid
          (valid_term_pair3 (valid_term_var (Or.inr (by simp))) (valid_term_var (Or.inr (by simp))) valid_term_zero)),
       ⟨by omega, by omega, by simp,
        valid_pure_eq (valid_term_var (Or.inr (by simp)))
          (valid_term_cons (valid_term_var (Or.inr (by simp))) (valid_term_var (Or.inr (by simp)))),
        valid_term_pair3 (valid_term_var (Or.inr (by simp)))
          (valid_term_cons (valid_term_var (Or.inr (by simp))) (valid_term_var (Or.inr (by simp))))
          (valid_term_var (Or.inr (by simp)))⟩⟩⟩

def AddO (α β γ : Term) : Form := hornDerivable addBody (pair3T α β γ)

/-- Layer 4c: Repeat `ω^e` `k` times (`BeeperPA.Ordinal.repeatOmega`). -/
def repeatOmegaBody : HornBody :=
  .or (.ex hv0 (.pure (.eq (.var hornV) (pair3T (.var hv0) .zero zeroO))))
      (.ex hv0 (.ex hv1 (.ex hv2
        (.and (.pure (.eq (.var hornV) (pair3T (.var hv0) (.succ (.var hv1)) (consO (.var hv0) (.var hv2)))))
              (.req (pair3T (.var hv0) (.var hv1) (.var hv2)))))))

theorem repeatOmegaBody_valid : repeatOmegaBody.Valid [] := by
  refine ⟨⟨by omega, by omega, by simp,
    valid_pure_eq (valid_term_var (Or.inl rfl))
      (valid_term_pair3 (valid_term_var (Or.inr (by simp))) valid_term_zero valid_term_zero)⟩, ?_⟩
  refine ⟨by omega, by omega, by simp, by omega, by omega, by simp, by omega, by omega, by simp,
    valid_pure_eq (valid_term_var (Or.inl rfl))
      (valid_term_pair3 (valid_term_var (Or.inr (by simp))) (valid_term_succ (valid_term_var (Or.inr (by simp))))
        (valid_term_cons (valid_term_var (Or.inr (by simp))) (valid_term_var (Or.inr (by simp))))),
    valid_term_pair3 (valid_term_var (Or.inr (by simp))) (valid_term_var (Or.inr (by simp))) (valid_term_var (Or.inr (by simp)))⟩

def RepeatOmegaO (e k γ : Term) : Form := hornDerivable repeatOmegaBody (pair3T e k γ)

/-- Layer 4d: Tower `τ(0) = 0`, `τ(k+1) = ω^{τ(k)}` (`BeeperPA.Ordinal.tau`). -/
def tauBody : HornBody :=
  .or (.pure (.eq (.var hornV) (pairT .zero zeroO)))
      (.ex hv0 (.ex hv1
        (.and (.pure (.eq (.var hornV) (pairT (.succ (.var hv0)) (omegaPowO (.var hv1)))))
              (.req (pairT (.var hv0) (.var hv1))))))

theorem tauBody_valid : tauBody.Valid [] := by
  refine ⟨valid_pure_eq (valid_term_var (Or.inl rfl)) (valid_term_pair valid_term_zero valid_term_zero), ?_⟩
  refine ⟨by omega, by omega, by simp, by omega, by omega, by simp,
    valid_pure_eq (valid_term_var (Or.inl rfl))
      (valid_term_pair (valid_term_succ (valid_term_var (Or.inr (by simp))))
        (valid_term_cons (valid_term_var (Or.inr (by simp))) valid_term_zero)),
    valid_term_pair (valid_term_var (Or.inr (by simp))) (valid_term_var (Or.inr (by simp)))⟩

def TauO (k α : Term) : Form := hornDerivable tauBody (pairT k α)

/-- Layer 4e: Successor predecessor `PredSuccO α β` (`BeeperPA.Ordinal.predSuccRaw α = some β`). -/
def predSuccBody : HornBody :=
  .or (.pure (.eq (.var hornV) (pairT oneO zeroO)))
      (.ex hv0 (.ex hv1 (.ex hv2 (.ex hv3
        (.and (.pure (.eq (.var hornV) (pairT (consO (.var hv0) (consO (.var hv1) (.var hv2))) (consO (.var hv0) (.var hv3)))))
              (.req (pairT (consO (.var hv1) (.var hv2)) (.var hv3))))))))

theorem predSuccBody_valid : predSuccBody.Valid [] := by
  refine ⟨valid_pure_eq (valid_term_var (Or.inl rfl))
    (valid_term_pair (valid_term_cons valid_term_zero valid_term_zero) valid_term_zero), ?_⟩
  refine ⟨by omega, by omega, by simp, by omega, by omega, by simp,
          by omega, by omega, by simp, by omega, by omega, by simp,
    valid_pure_eq (valid_term_var (Or.inl rfl))
      (valid_term_pair
        (valid_term_cons (valid_term_var (Or.inr (by simp)))
          (valid_term_cons (valid_term_var (Or.inr (by simp))) (valid_term_var (Or.inr (by simp)))))
        (valid_term_cons (valid_term_var (Or.inr (by simp))) (valid_term_var (Or.inr (by simp))))),
    valid_term_pair (valid_term_cons (valid_term_var (Or.inr (by simp))) (valid_term_var (Or.inr (by simp))))
      (valid_term_var (Or.inr (by simp)))⟩

def PredSuccO (α β : Term) : Form := hornDerivable predSuccBody (pairT α β)

/-- Layer 4f: Successor / limit classification (`BeeperPA.Ordinal.isSuccRaw`). -/
def isSuccBody : HornBody :=
  .or (.pure (.eq (.var hornV) oneO))
      (.ex hv0 (.ex hv1 (.ex hv2
        (.and (.pure (.eq (.var hornV) (consO (.var hv0) (consO (.var hv1) (.var hv2)))))
              (.req (consO (.var hv1) (.var hv2)))))))

theorem isSuccBody_valid : isSuccBody.Valid [] := by
  refine ⟨valid_pure_eq (valid_term_var (Or.inl rfl)) (valid_term_cons valid_term_zero valid_term_zero), ?_⟩
  refine ⟨by omega, by omega, by simp, by omega, by omega, by simp, by omega, by omega, by simp,
    valid_pure_eq (valid_term_var (Or.inl rfl))
      (valid_term_cons (valid_term_var (Or.inr (by simp)))
        (valid_term_cons (valid_term_var (Or.inr (by simp))) (valid_term_var (Or.inr (by simp))))),
    valid_term_cons (valid_term_var (Or.inr (by simp))) (valid_term_var (Or.inr (by simp)))⟩

def IsSuccO (α : Term) : Form := hornDerivable isSuccBody α
def IsLimitO (α : Term) : Form := .and (.neg (.eq α zeroO)) (.neg (IsSuccO α))

/-- Layer 5: Buchholz–Wainer fundamental sequence `FundO α x β` (`BeeperPA.Ordinal.rawFund x α = β`,
    with `x + 1` copies for `ω^{γ+1}`). -/
def fundBody : HornBody :=
  .or (.ex hv0 (.pure (.eq (.var hornV) (pair3T zeroO (.var hv0) zeroO))))
  (.or (.ex hv0 (.pure (.eq (.var hornV) (pair3T oneO (.var hv0) zeroO))))
  (.or (.ex hv0 (.ex hv1 (.ex hv2 (.ex hv3 (.ex hv4
         (.and (.pure (.eq (.var hornV) (pair3T (omegaPowO (consO (.var hv0) (.var hv1))) (.var hv2) (.var hv4))))
         (.and (.pure (PredSuccO (consO (.var hv0) (.var hv1)) (.var hv3)))
               (.pure (RepeatOmegaO (.var hv3) (.succ (.var hv2)) (.var hv4))))))))))
  (.or (.ex hv0 (.ex hv1 (.ex hv2 (.ex hv3
         (.and (.pure (.eq (.var hornV) (pair3T (omegaPowO (consO (.var hv0) (.var hv1))) (.var hv2) (omegaPowO (.var hv3)))))
         (.and (.pure (.neg (IsSuccO (consO (.var hv0) (.var hv1)))))
               (.req (pair3T (consO (.var hv0) (.var hv1)) (.var hv2) (.var hv3)))))))))
       (.ex hv0 (.ex hv1 (.ex hv2 (.ex hv3 (.ex hv4
         (.and (.pure (.eq (.var hornV) (pair3T (consO (.var hv0) (consO (.var hv1) (.var hv2))) (.var hv3) (consO (.var hv0) (.var hv4)))))
               (.req (pair3T (consO (.var hv1) (.var hv2)) (.var hv3) (.var hv4))))))))))))

theorem fundBody_valid : fundBody.Valid [] := by
  refine ⟨⟨by omega, by omega, by simp,
    valid_pure_eq (valid_term_var (Or.inl rfl))
      (valid_term_pair3 valid_term_zero (valid_term_var (Or.inr (by simp))) valid_term_zero)⟩, ?_⟩
  refine ⟨⟨by omega, by omega, by simp,
    valid_pure_eq (valid_term_var (Or.inl rfl))
      (valid_term_pair3 (valid_term_cons valid_term_zero valid_term_zero) (valid_term_var (Or.inr (by simp))) valid_term_zero)⟩, ?_⟩
  refine ⟨⟨by omega, by omega, by simp, by omega, by omega, by simp,
           by omega, by omega, by simp, by omega, by omega, by simp,
           by omega, by omega, by simp,
    valid_pure_eq (valid_term_var (Or.inl rfl))
      (valid_term_pair3
        (valid_term_cons (valid_term_cons (valid_term_var (Or.inr (by simp))) (valid_term_var (Or.inr (by simp)))) valid_term_zero)
        (valid_term_var (Or.inr (by simp))) (valid_term_var (Or.inr (by simp)))),
    valid_pure_horn predSuccBody_valid
      (valid_term_pair (valid_term_cons (valid_term_var (Or.inr (by simp))) (valid_term_var (Or.inr (by simp))))
        (valid_term_var (Or.inr (by simp)))),
    valid_pure_horn repeatOmegaBody_valid
      (valid_term_pair3 (valid_term_var (Or.inr (by simp)))
        (valid_term_succ (valid_term_var (Or.inr (by simp)))) (valid_term_var (Or.inr (by simp))))⟩, ?_⟩
  refine ⟨⟨by omega, by omega, by simp, by omega, by omega, by simp,
           by omega, by omega, by simp, by omega, by omega, by simp,
    valid_pure_eq (valid_term_var (Or.inl rfl))
      (valid_term_pair3
        (valid_term_cons (valid_term_cons (valid_term_var (Or.inr (by simp))) (valid_term_var (Or.inr (by simp)))) valid_term_zero)
        (valid_term_var (Or.inr (by simp)))
        (valid_term_cons (valid_term_var (Or.inr (by simp))) valid_term_zero)),
    valid_pure_neg (valid_pure_horn isSuccBody_valid
      (valid_term_cons (valid_term_var (Or.inr (by simp))) (valid_term_var (Or.inr (by simp))))),
    valid_term_pair3 (valid_term_cons (valid_term_var (Or.inr (by simp))) (valid_term_var (Or.inr (by simp))))
      (valid_term_var (Or.inr (by simp))) (valid_term_var (Or.inr (by simp)))⟩, ?_⟩
  refine ⟨by omega, by omega, by simp, by omega, by omega, by simp,
          by omega, by omega, by simp, by omega, by omega, by simp,
          by omega, by omega, by simp,
    valid_pure_eq (valid_term_var (Or.inl rfl))
      (valid_term_pair3
        (valid_term_cons (valid_term_var (Or.inr (by simp)))
          (valid_term_cons (valid_term_var (Or.inr (by simp))) (valid_term_var (Or.inr (by simp)))))
        (valid_term_var (Or.inr (by simp)))
        (valid_term_cons (valid_term_var (Or.inr (by simp))) (valid_term_var (Or.inr (by simp))))),
    valid_term_pair3 (valid_term_cons (valid_term_var (Or.inr (by simp))) (valid_term_var (Or.inr (by simp))))
      (valid_term_var (Or.inr (by simp))) (valid_term_var (Or.inr (by simp)))⟩

def FundO (α x β : Term) : Form := hornDerivable fundBody (pair3T α x β)

/-! ## 4. Hardy Step, Hardy Run, `HaltsIn`, and `H_Hardy` -/

/-- One step of the Hardy hierarchy machine: `(α, x) ↦ (fund α x, if isSucc α then x+1 else x)`. -/
def HardyStepO (α x α' x' : Term) : Form :=
  .and (FundO α x α')
    (.or (.and (IsSuccO α) (.eq x' (.succ x)))
         (.and (.neg (IsSuccO α)) (.eq x' x)))

/-- Reserved bound variables (`850..858`, all inside `[800, 906)`) for `HardyRun` & `HaltsIn`. -/
macro "hrB" : term => `((850 : Nat))
macro "hrC" : term => `((851 : Nat))
macro "hrI" : term => `((852 : Nat))
macro "hrA1" : term => `((853 : Nat))
macro "hrX1" : term => `((854 : Nat))
macro "hrA2" : term => `((855 : Nat))
macro "hrX2" : term => `((856 : Nat))
macro "hrY" : term => `((857 : Nat))
macro "hrQ" : term => `((858 : Nat))

/-- `(b, c)` encodes a valid `T`-step Hardy trace starting at `(α, x)` and reaching `(0, y)` at step `T`. -/
def HardyRun (b c T α x : Term) : Form :=
  .and (betaAt hrQ b c .zero (pairT α x))
  (.and
    (.bAll hrI T
      (.ex hrA1 (.ex hrX1 (.ex hrA2 (.ex hrX2
        (.and (betaAt hrQ b c (.var hrI) (pairT (.var hrA1) (.var hrX1)))
        (.and (betaAt hrQ b c (.succ (.var hrI)) (pairT (.var hrA2) (.var hrX2)))
              (HardyStepO (.var hrA1) (.var hrX1) (.var hrA2) (.var hrX2)))))))))
    (.ex hrY (betaAt hrQ b c T (pairT zeroO (.var hrY)))))

/-- Hardy iteration from `(α, x)` halts in `T` steps. -/
def HaltsIn (α x T : Term) : Form :=
  .ex hrB (.ex hrC (HardyRun (.var hrB) (.var hrC) T α x))

/-- Canonical shared bridge sentence `H_Hardy`:
    `∀ n τ, TauO (n + 3) τ → ∃ T, HaltsIn τ n T`. -/
def H_Hardy : Form :=
  .all 0 (.all 1 (.imp (TauO (.succ (.succ (.succ (.var 0)))) (.var 1))
    (.ex 2 (HaltsIn (.var 1) (.var 0) (.var 2)))))

/-- Equivalent existential form of `H_Hardy`:
    `∀ n, ∃ τ T, TauO (n + 3) τ ∧ HaltsIn τ n T`. -/
def H_Hardy_exists : Form :=
  .all 0 (.ex 1 (.ex 2 (.and (TauO (.succ (.succ (.succ (.var 0)))) (.var 1))
                             (HaltsIn (.var 1) (.var 0) (.var 2)))))

theorem hardyStepO_boundIn (α x α' x' : Term) : AllBoundIn 800 906 (HardyStepO α x α' x') :=
  allBoundIn_and (hornDerivable_boundIn fundBody_valid _)
    (allBoundIn_or (allBoundIn_and (hornDerivable_boundIn isSuccBody_valid _) (allBoundIn_eq _ _ _ _))
                   (allBoundIn_and (allBoundIn_neg (hornDerivable_boundIn isSuccBody_valid _)) (allBoundIn_eq _ _ _ _)))

theorem hardyRun_boundIn (b c T α x : Term) : AllBoundIn 800 906 (HardyRun b c T α x) :=
  allBoundIn_and (allBoundIn_betaAt (by omega) (by omega))
    (allBoundIn_and
      (allBoundIn_bAll (by omega) (by omega)
        (allBoundIn_ex (by omega) (by omega) (allBoundIn_ex (by omega) (by omega)
          (allBoundIn_ex (by omega) (by omega) (allBoundIn_ex (by omega) (by omega)
            (allBoundIn_and (allBoundIn_betaAt (by omega) (by omega))
              (allBoundIn_and (allBoundIn_betaAt (by omega) (by omega))
                (hardyStepO_boundIn _ _ _ _))))))))
      (allBoundIn_ex (by omega) (by omega) (allBoundIn_betaAt (by omega) (by omega))))

theorem haltsIn_boundIn (α x T : Term) : AllBoundIn 800 906 (HaltsIn α x T) :=
  allBoundIn_ex (by omega) (by omega) (allBoundIn_ex (by omega) (by omega) (hardyRun_boundIn _ _ _ _ _))

/-! ## 4b. Substitution Lemmas (Keep Forms & Pair Terms Folded!) -/

theorem pairT_subst (a b : Term) (x : Nat) (s : Term) :
    (pairT a b).subst x s = pairT (a.subst x s) (b.subst x s) := by
  simp [pairT, TMLibPA.CertifiedArithmetic.positivePair, Term.subst]
theorem consO_subst (a b : Term) (x : Nat) (s : Term) :
    (consO a b).subst x s = consO (a.subst x s) (b.subst x s) := by
  simp [consO, consT, pairT_subst, Term.subst]
theorem omegaPowO_subst (e : Term) (x : Nat) (s : Term) :
    (omegaPowO e).subst x s = omegaPowO (e.subst x s) := by
  simp [omegaPowO, consO_subst, zeroO, Term.subst]
theorem pair3T_subst (a b c : Term) (x : Nat) (s : Term) :
    (pair3T a b c).subst x s = pair3T (a.subst x s) (b.subst x s) (c.subst x s) := by
  simp [pair3T, pairT_subst]
theorem consO_vars (a b : Term) (z : Nat) :
    z ∈ (consO a b).vars ↔ z ∈ a.vars ∨ z ∈ b.vars := by
  simp [consO, consT, pairT_vars, Term.vars]
theorem pair3T_vars (a b c : Term) (z : Nat) :
    z ∈ (pair3T a b c).vars ↔ z ∈ a.vars ∨ z ∈ b.vars ∨ z ∈ c.vars := by
  simp [pair3T, pairT_vars, or_assoc]
theorem zeroO_subst (x : Nat) (s : Term) : zeroO.subst x s = zeroO := rfl
theorem oneO_subst (x : Nat) (s : Term) : oneO.subst x s = oneO := by
  simp [oneO, omegaPowO_subst, zeroO_subst]
theorem twoO_subst (x : Nat) (s : Term) : twoO.subst x s = twoO := by
  simp [twoO, consO_subst, zeroO_subst]
theorem threeO_subst (x : Nat) (s : Term) : threeO.subst x s = threeO := by
  simp [threeO, consO_subst, zeroO_subst]

theorem form_subst_and (a b : Form) (x : Nat) (s : Term) :
    (Form.and a b).subst x s = .and (a.subst x s) (b.subst x s) := rfl
theorem form_subst_or (a b : Form) (x : Nat) (s : Term) :
    (Form.or a b).subst x s = .or (a.subst x s) (b.subst x s) := rfl
theorem form_subst_ex_ne {y x : Nat} (hyx : y ≠ x) (a : Form) (s : Term) :
    (Form.ex y a).subst x s = .ex y (a.subst x s) := by
  simp [Form.ex, Form.subst, hyx]
theorem form_subst_all_ne {y x : Nat} (hyx : y ≠ x) (a : Form) (s : Term) :
    (Form.all y a).subst x s = .all y (a.subst x s) := by
  simp [Form.subst, hyx]
theorem form_subst_iff (a b : Form) (x : Nat) (s : Term) :
    (Form.iff a b).subst x s = .iff (a.subst x s) (b.subst x s) := rfl

theorem isRawE0_subst {x : Nat} (hx : x < 900 ∨ 906 ≤ x) (t s : Term) :
    (IsRawE0 t).subst x s = IsRawE0 (t.subst x s) :=
  hornDerivable_subst rawE0Body_valid t hx s
theorem cmpO_subst {x : Nat} (hx : x < 900 ∨ 906 ≤ x) (a b r s : Term) :
    (CmpO a b r).subst x s = CmpO (a.subst x s) (b.subst x s) (r.subst x s) := by
  rw [CmpO, hornDerivable_subst cmpBody_valid _ hx s, pair3T_subst]; rfl
theorem isCNF_subst {x : Nat} (hx : x < 900 ∨ 906 ≤ x) (t s : Term) :
    (IsCNF t).subst x s = IsCNF (t.subst x s) :=
  hornDerivable_subst isCNFBody_valid t hx s
theorem appendO_subst {x : Nat} (hx : x < 900 ∨ 906 ≤ x) (a b c s : Term) :
    (AppendO a b c).subst x s = AppendO (a.subst x s) (b.subst x s) (c.subst x s) := by
  rw [AppendO, hornDerivable_subst appendBody_valid _ hx s, pair3T_subst]; rfl
theorem addO_subst {x : Nat} (hx : x < 900 ∨ 906 ≤ x) (a b c s : Term) :
    (AddO a b c).subst x s = AddO (a.subst x s) (b.subst x s) (c.subst x s) := by
  rw [AddO, hornDerivable_subst addBody_valid _ hx s, pair3T_subst]; rfl
theorem repeatOmegaO_subst {x : Nat} (hx : x < 900 ∨ 906 ≤ x) (e k g s : Term) :
    (RepeatOmegaO e k g).subst x s = RepeatOmegaO (e.subst x s) (k.subst x s) (g.subst x s) := by
  rw [RepeatOmegaO, hornDerivable_subst repeatOmegaBody_valid _ hx s, pair3T_subst]; rfl
theorem tauO_subst {x : Nat} (hx : x < 900 ∨ 906 ≤ x) (k a s : Term) :
    (TauO k a).subst x s = TauO (k.subst x s) (a.subst x s) := by
  rw [TauO, hornDerivable_subst tauBody_valid _ hx s, pairT_subst]; rfl
theorem predSuccO_subst {x : Nat} (hx : x < 900 ∨ 906 ≤ x) (a b s : Term) :
    (PredSuccO a b).subst x s = PredSuccO (a.subst x s) (b.subst x s) := by
  rw [PredSuccO, hornDerivable_subst predSuccBody_valid _ hx s, pairT_subst]; rfl
theorem isSuccO_subst {x : Nat} (hx : x < 900 ∨ 906 ≤ x) (a s : Term) :
    (IsSuccO a).subst x s = IsSuccO (a.subst x s) :=
  hornDerivable_subst isSuccBody_valid a hx s
theorem isLimitO_subst {x : Nat} (hx : x < 900 ∨ 906 ≤ x) (a s : Term) :
    (IsLimitO a).subst x s = IsLimitO (a.subst x s) := by
  simp [IsLimitO, form_subst_and, Form.subst, zeroO_subst, isSuccO_subst hx a s]
theorem fundO_subst {x : Nat} (hx : x < 900 ∨ 906 ≤ x) (a y b s : Term) :
    (FundO a y b).subst x s = FundO (a.subst x s) (y.subst x s) (b.subst x s) := by
  rw [FundO, hornDerivable_subst fundBody_valid _ hx s, pair3T_subst]; rfl

theorem isRawE0_boundIn (a : Term) : AllBoundIn 800 906 (IsRawE0 a) := hornDerivable_boundIn rawE0Body_valid a
theorem cmpO_boundIn (a b r : Term) : AllBoundIn 800 906 (CmpO a b r) := hornDerivable_boundIn cmpBody_valid _
theorem isCNF_boundIn (a : Term) : AllBoundIn 800 906 (IsCNF a) := hornDerivable_boundIn isCNFBody_valid a
theorem appendO_boundIn (a b c : Term) : AllBoundIn 800 906 (AppendO a b c) := hornDerivable_boundIn appendBody_valid _
theorem addO_boundIn (a b c : Term) : AllBoundIn 800 906 (AddO a b c) := hornDerivable_boundIn addBody_valid _
theorem repeatOmegaO_boundIn (e k g : Term) : AllBoundIn 800 906 (RepeatOmegaO e k g) := hornDerivable_boundIn repeatOmegaBody_valid _
theorem tauO_boundIn (k a : Term) : AllBoundIn 800 906 (TauO k a) := hornDerivable_boundIn tauBody_valid _
theorem predSuccO_boundIn (a b : Term) : AllBoundIn 800 906 (PredSuccO a b) := hornDerivable_boundIn predSuccBody_valid _
theorem isSuccO_boundIn (a : Term) : AllBoundIn 800 906 (IsSuccO a) := hornDerivable_boundIn isSuccBody_valid a
theorem isLimitO_boundIn (a : Term) : AllBoundIn 800 906 (IsLimitO a) :=
  allBoundIn_and (allBoundIn_neg (allBoundIn_eq _ _ _ _)) (allBoundIn_neg (isSuccO_boundIn a))
theorem fundO_boundIn (a x b : Term) : AllBoundIn 800 906 (FundO a x b) := hornDerivable_boundIn fundBody_valid _

/-! ## 5. Arithmetic, Disjunction, and Closed-Variable Instantiation Helpers -/

theorem addLtAddR {Γ : List Form} (c : Term) {a b : Term} (h : Prov Γ (.lt a b)) :
    Prov Γ (.lt (.add a c) (.add b c)) :=
  ltRwR (.add a c) (addComm c b) (ltRwL (.add c b) (addComm c a) (addLtAddL c h))

theorem addLtAdd {Γ : List Form} {a1 a2 b1 b2 : Term}
    (ha : Prov Γ (.lt a1 a2)) (hb : Prov Γ (.lt b1 b2)) :
    Prov Γ (.lt (.add a1 b1) (.add a2 b2)) :=
  ltTransCtx (addLtAddR b1 ha) (addLtAddL a2 hb)

theorem orE3 {Γ : List Form} {a b c q : Form}
    (hor : Prov Γ (.or a (.or b c)))
    (ha : Prov (a :: Γ) q) (hb : Prov (b :: Γ) q) (hc : Prov (c :: Γ) q) : Prov Γ q :=
  orE hor ha (orE assumeHead
    (weakSub (fun f hf => by
      rcases List.mem_cons.mp hf with rfl | hm
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hm)) hb)
    (weakSub (fun f hf => by
      rcases List.mem_cons.mp hf with rfl | hm
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hm)) hc))

theorem orE4 {Γ : List Form} {a b c d q : Form}
    (hor : Prov Γ (.or a (.or b (.or c d))))
    (ha : Prov (a :: Γ) q) (hb : Prov (b :: Γ) q)
    (hc : Prov (c :: Γ) q) (hd : Prov (d :: Γ) q) : Prov Γ q :=
  orE hor ha (orE3 assumeHead
    (weakSub (fun f hf => by rcases List.mem_cons.mp hf with rfl | hm; exact List.mem_cons_self; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hm)) hb)
    (weakSub (fun f hf => by rcases List.mem_cons.mp hf with rfl | hm; exact List.mem_cons_self; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hm)) hc)
    (weakSub (fun f hf => by rcases List.mem_cons.mp hf with rfl | hm; exact List.mem_cons_self; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hm)) hd))

theorem orE5 {Γ : List Form} {a b c d e q : Form}
    (hor : Prov Γ (.or a (.or b (.or c (.or d e)))))
    (ha : Prov (a :: Γ) q) (hb : Prov (b :: Γ) q) (hc : Prov (c :: Γ) q)
    (hd : Prov (d :: Γ) q) (he : Prov (e :: Γ) q) : Prov Γ q :=
  orE hor ha (orE4 assumeHead
    (weakSub (fun f hf => by rcases List.mem_cons.mp hf with rfl | hm; exact List.mem_cons_self; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hm)) hb)
    (weakSub (fun f hf => by rcases List.mem_cons.mp hf with rfl | hm; exact List.mem_cons_self; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hm)) hc)
    (weakSub (fun f hf => by rcases List.mem_cons.mp hf with rfl | hm; exact List.mem_cons_self; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hm)) hd)
    (weakSub (fun f hf => by rcases List.mem_cons.mp hf with rfl | hm; exact List.mem_cons_self; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hm)) he))

theorem exE4 {Γ : List Form} (x1 x2 x3 x4 : Nat) {p q : Form}
    (hx1 : FreshInCtx x1 Γ) (hx2 : FreshInCtx x2 Γ) (hx3 : FreshInCtx x3 Γ) (hx4 : FreshInCtx x4 Γ)
    (hq1 : x1 ∉ q.freeVars) (hq2 : x2 ∉ q.freeVars) (hq3 : x3 ∉ q.freeVars) (hq4 : x4 ∉ q.freeVars)
    (hex : Prov Γ (.ex x1 (.ex x2 (.ex x3 (.ex x4 p)))))
    (hbody : Prov (p :: Γ) q) : Prov Γ q :=
  exE x1 hx1 hq1 hex (exE3 x2 x3 x4
    (freshInCtx_cons (not_mem_freeVars_ex_self x2 _) hx2)
    (freshInCtx_cons (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex_self x3 _))) hx3)
    (freshInCtx_cons (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex_self x4 _))))) hx4)
    hq2 hq3 hq4 assumeHead
    (weakSub (fun f hf => by rcases List.mem_cons.mp hf with rfl | hm; exact List.mem_cons_self; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hm)) hbody))

theorem exE5 {Γ : List Form} (x1 x2 x3 x4 x5 : Nat) {p q : Form}
    (hx1 : FreshInCtx x1 Γ) (hx2 : FreshInCtx x2 Γ) (hx3 : FreshInCtx x3 Γ) (hx4 : FreshInCtx x4 Γ) (hx5 : FreshInCtx x5 Γ)
    (hq1 : x1 ∉ q.freeVars) (hq2 : x2 ∉ q.freeVars) (hq3 : x3 ∉ q.freeVars) (hq4 : x4 ∉ q.freeVars) (hq5 : x5 ∉ q.freeVars)
    (hex : Prov Γ (.ex x1 (.ex x2 (.ex x3 (.ex x4 (.ex x5 p))))))
    (hbody : Prov (p :: Γ) q) : Prov Γ q :=
  exE x1 hx1 hq1 hex (exE4 x2 x3 x4 x5
    (freshInCtx_cons (not_mem_freeVars_ex_self x2 _) hx2)
    (freshInCtx_cons (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex_self x3 _))) hx3)
    (freshInCtx_cons (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex_self x4 _))))) hx4)
    (freshInCtx_cons (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex_self x5 _))))))) hx5)
    hq2 hq3 hq4 hq5 assumeHead
    (weakSub (fun f hf => by rcases List.mem_cons.mp hf with rfl | hm; exact List.mem_cons_self; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hm)) hbody))

theorem lt3Cases {Γ : List Form} {r : Term} {q : Form}
    (hr : Prov Γ (.lt r (.succ (.succ (.succ .zero)))))
    (h0 : Prov (.eq r .zero :: Γ) q)
    (h1 : Prov (.eq r (.succ .zero) :: Γ) q)
    (h2 : Prov (.eq r (.succ (.succ .zero)) :: Γ) q) : Prov Γ q :=
  ltSuccE hr
    (ltSuccE assumeHead
      (ltSuccE assumeHead
        (botE (negE (ltZeroCtx r) assumeHead))
        (weakSub (fun f hf => by
          rcases List.mem_cons.mp hf with rfl | hm
          · exact List.mem_cons_self
          · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hm))) h0))
      (weakSub (fun f hf => by
        rcases List.mem_cons.mp hf with rfl | hm
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hm)) h1))
    h2

/-- `horn_intro` for terms outside `[800, 906)` (e.g., closed scratch vars `906..915`). -/
theorem horn_intro_out {Γ : List Form} {body : HornBody} (hv : body.Valid [])
    {t : Term} (ht : TermOutside 800 906 t)
    (h : Prov Γ ((body.eval (hornDerivable body)).subst hornV t)) :
    Prov Γ (hornDerivable body t) := by
  have h1 := allE hornV t
    (.imp (body.eval (hornDerivable body)) (hornDerivable body (.var hornV)))
    (safe_of_boundIn_outside
      (allBoundIn_imp (HornBody.valid_eval_boundIn (fun u => hornDerivable_boundIn hv u) hv)
                      (hornDerivable_boundIn hv _)) ht)
    (ofDerives (Γ := Γ) (horn_intro_closed hv))
  rw [show (Form.imp (body.eval (hornDerivable body)) (hornDerivable body (.var hornV))).subst hornV t =
      .imp ((body.eval (hornDerivable body)).subst hornV t) (hornDerivable body t) by
    simp only [Form.subst, hornDerivable_subst hv (.var hornV) (x := hornV) (Or.inl (by omega)),
      Term.subst, ↓reduceIte]] at h1
  exact impE h1 h

/-- `horn_elim` for terms outside `[800, 906)` (e.g., closed scratch vars `906..915`). -/
theorem horn_elim_out {Γ : List Form} {body : HornBody} (hv : body.Valid [])
    {t : Term} (ht : TermOutside 800 906 t)
    (h : Prov Γ (hornDerivable body t)) :
    Prov Γ ((body.eval (hornDerivable body)).subst hornV t) := by
  have h1 := allE 906 t
    (.imp (hornDerivable body (.var 906)) ((body.eval (hornDerivable body)).subst hornV (.var 906)))
    (safe_of_boundIn_outside
      (allBoundIn_imp (hornDerivable_boundIn hv _)
        (fun y hy => by
          rw [boundVars_subst] at hy
          exact HornBody.valid_eval_boundIn (fun u => hornDerivable_boundIn hv u) hv y hy)) ht)
    (ofDerives (Γ := Γ) (horn_elim_closed hv))
  have h906NF : 906 ∉ (body.eval (hornDerivable body)).freeVars := by
    intro hm
    rcases HornBody.valid_eval_freeVars (P := fun _ => False)
        (fun u w hw => Or.inl (hornDerivable_freeVars hv u w hw)) hv 906 hm with h1 | h2 | h3
    · omega
    · exact nomatch h2
    · exact h3
  have h906NB : 906 ∉ boundVars (body.eval (hornDerivable body)) := fun hm => by
    have := HornBody.valid_eval_boundIn (fun u => hornDerivable_boundIn hv u) hv 906 hm; omega
  rw [show (Form.imp (hornDerivable body (.var 906))
        ((body.eval (hornDerivable body)).subst hornV (.var 906))).subst 906 t =
      .imp (hornDerivable body t) ((body.eval (hornDerivable body)).subst hornV t) by
    simp only [Form.subst, hornDerivable_subst hv (.var 906) (x := 906) (Or.inr (by omega)),
      Term.subst, ↓reduceIte, form_subst_comp_not_mem _ hornV 906 t h906NF h906NB]] at h1
  exact impE h1 h

/-- Congruence for terms outside `[800, 906)`. -/
theorem hornDerivable_congr_out {Γ : List Form} {body : HornBody} (hv : body.Valid [])
    {t1 t2 : Term} (ht1 : TermOutside 800 906 t1) (ht2 : TermOutside 800 906 t2)
    (heq : Prov Γ (.eq t1 t2)) (hd : Prov Γ (hornDerivable body t1)) :
    Prov Γ (hornDerivable body t2) := by
  let w : Nat := max 906 (freshVar (t1.vars ++ t2.vars))
  have hw906 : 906 ≤ w := Nat.le_max_left _ _
  have hbw : Below w (t1.vars ++ t2.vars) := below_mono (Nat.le_max_right _ _) (below_freshVar _)
  have hw1 : w ∉ t1.vars := below_not_mem (below_appendL hbw) (Nat.le_refl _)
  have hw2 : w ∉ t2.vars := below_not_mem (below_appendR hbw) (Nat.le_refl _)
  have hRes := eqSubstCtx w t1 t2 (hornDerivable body (.var w))
    (safe_of_boundIn_outside (hornDerivable_boundIn hv _) ht1)
    (safe_of_boundIn_outside (hornDerivable_boundIn hv _) ht2)
    heq (by rwa [hornDerivable_subst hv (.var w) (x := w) (Or.inr hw906), show (Term.var w).subst w t1 = t1 by simp [Term.subst]])
  rwa [hornDerivable_subst hv (.var w) (x := w) (Or.inr hw906), show (Term.var w).subst w t2 = t2 by simp [Term.subst]] at hRes

theorem termOutside_pairT {lo hi : Nat} {a b : Term}
    (ha : TermOutside lo hi a) (hb : TermOutside lo hi b) : TermOutside lo hi (pairT a b) := by
  intro x hx; rcases (pairT_vars a b x).mp hx with h | h; exact ha x h; exact hb x h
theorem termOutside_consO {lo hi : Nat} {a b : Term}
    (ha : TermOutside lo hi a) (hb : TermOutside lo hi b) : TermOutside lo hi (consO a b) :=
  termOutside_pairT (termOutside_succ ha) (termOutside_succ hb)
theorem termOutside_pair3T {lo hi : Nat} {a b c : Term}
    (ha : TermOutside lo hi a) (hb : TermOutside lo hi b) (hc : TermOutside lo hi c) :
    TermOutside lo hi (pair3T a b c) :=
  termOutside_pairT (termOutside_pairT ha hb) hc

/-- Instantiate closed `∀ 906, F` at any `TermBelow 800 t`. -/
theorem inst1 {Γ : List Form} {F : Form} (h : Derives (.all 906 F))
    (hB : AllBoundIn 800 906 F) {t : Term} (ht : TermBelow 800 t) :
    Prov Γ (F.subst 906 t) :=
  allE 906 t F (safe_of_boundIn_below hB ht) (ofDerives (Γ := Γ) h)

/-- Instantiate closed `∀ 906, ∀ 907, F` at any `TermBelow 800 t1 t2`. -/
theorem inst2 {Γ : List Form} {F : Form} (h : Derives (.all 906 (.all 907 F)))
    (hB : AllBoundIn 800 906 F) {t1 t2 : Term}
    (ht1 : TermBelow 800 t1) (ht2 : TermBelow 800 t2) :
    Prov Γ ((F.subst 906 t1).subst 907 t2) := by
  have h1 := allE 906 t1 (.all 907 F)
    (safe_of_boundIn_below (allBoundIn_all (lo := 800) (hi := 908) (by omega) (by omega)
      (allBoundIn_mono (by omega) (by omega) hB)) ht1)
    (ofDerives (Γ := Γ) h)
  simp only [Form.subst, show (907 : Nat) ≠ 906 by omega, ↓reduceIte] at h1
  exact allE 907 t2 (F.subst 906 t1)
    (safe_of_boundIn_below (fun y hy => hB y (by rwa [boundVars_subst] at hy)) ht2) h1

/-- Instantiate closed `∀ 906, ∀ 907, ∀ 908, F`. -/
theorem inst3 {Γ : List Form} {F : Form} (h : Derives (.all 906 (.all 907 (.all 908 F))))
    (hB : AllBoundIn 800 906 F) {t1 t2 t3 : Term}
    (ht1 : TermBelow 800 t1) (ht2 : TermBelow 800 t2) (ht3 : TermBelow 800 t3) :
    Prov Γ (((F.subst 906 t1).subst 907 t2).subst 908 t3) := by
  have h1 := allE 906 t1 (.all 907 (.all 908 F))
    (safe_of_boundIn_below (allBoundIn_all (lo := 800) (hi := 909) (by omega) (by omega)
      (allBoundIn_all (lo := 800) (hi := 909) (by omega) (by omega)
        (allBoundIn_mono (by omega) (by omega) hB))) ht1)
    (ofDerives (Γ := Γ) h)
  simp only [Form.subst, show (907 : Nat) ≠ 906 by omega, show (908 : Nat) ≠ 906 by omega, ↓reduceIte] at h1
  have h2 := allE 907 t2 (.all 908 (F.subst 906 t1))
    (safe_of_boundIn_below (allBoundIn_all (lo := 800) (hi := 909) (by omega) (by omega)
      (fun y hy => by rw [boundVars_subst] at hy; exact allBoundIn_mono (by omega) (by omega) hB y hy)) ht2) h1
  simp only [Form.subst, show (908 : Nat) ≠ 907 by omega, ↓reduceIte] at h2
  exact allE 908 t3 ((F.subst 906 t1).subst 907 t2)
    (safe_of_boundIn_below (fun y hy => by rw [boundVars_subst, boundVars_subst] at hy; exact hB y hy) ht3) h2

/-- Instantiate closed `∀ 906, ∀ 907, ∀ 908, ∀ 909, F`. -/
theorem inst4 {Γ : List Form} {F : Form} (h : Derives (.all 906 (.all 907 (.all 908 (.all 909 F)))))
    (hB : AllBoundIn 800 906 F) {t1 t2 t3 t4 : Term}
    (ht1 : TermBelow 800 t1) (ht2 : TermBelow 800 t2)
    (ht3 : TermBelow 800 t3) (ht4 : TermBelow 800 t4) :
    Prov Γ ((((F.subst 906 t1).subst 907 t2).subst 908 t3).subst 909 t4) := by
  have h1 := allE 906 t1 (.all 907 (.all 908 (.all 909 F)))
    (safe_of_boundIn_below (allBoundIn_all (lo := 800) (hi := 910) (by omega) (by omega)
      (allBoundIn_all (lo := 800) (hi := 910) (by omega) (by omega)
        (allBoundIn_all (lo := 800) (hi := 910) (by omega) (by omega)
          (allBoundIn_mono (by omega) (by omega) hB)))) ht1)
    (ofDerives (Γ := Γ) h)
  simp only [Form.subst, show (907 : Nat) ≠ 906 by omega, show (908 : Nat) ≠ 906 by omega,
    show (909 : Nat) ≠ 906 by omega, ↓reduceIte] at h1
  have h2 := allE 907 t2 (.all 908 (.all 909 (F.subst 906 t1)))
    (safe_of_boundIn_below (allBoundIn_all (lo := 800) (hi := 910) (by omega) (by omega)
      (allBoundIn_all (lo := 800) (hi := 910) (by omega) (by omega)
        (fun y hy => by rw [boundVars_subst] at hy; exact allBoundIn_mono (by omega) (by omega) hB y hy))) ht2) h1
  simp only [Form.subst, show (908 : Nat) ≠ 907 by omega, show (909 : Nat) ≠ 907 by omega, ↓reduceIte] at h2
  have h3 := allE 908 t3 (.all 909 ((F.subst 906 t1).subst 907 t2))
    (safe_of_boundIn_below (allBoundIn_all (lo := 800) (hi := 910) (by omega) (by omega)
      (fun y hy => by rw [boundVars_subst, boundVars_subst] at hy; exact allBoundIn_mono (by omega) (by omega) hB y hy)) ht3) h2
  simp only [Form.subst, show (909 : Nat) ≠ 908 by omega, ↓reduceIte] at h3
  exact allE 909 t4 (((F.subst 906 t1).subst 907 t2).subst 908 t3)
    (safe_of_boundIn_below (fun y hy => by
      rw [boundVars_subst, boundVars_subst, boundVars_subst] at hy; exact hB y hy) ht4) h3

/-- Instantiate closed `∀ 906, ∀ 907, ∀ 908, ∀ 909, ∀ 910, F`. -/
theorem inst5 {Γ : List Form} {F : Form} (h : Derives (.all 906 (.all 907 (.all 908 (.all 909 (.all 910 F))))))
    (hB : AllBoundIn 800 906 F) {t1 t2 t3 t4 t5 : Term}
    (ht1 : TermBelow 800 t1) (ht2 : TermBelow 800 t2) (ht3 : TermBelow 800 t3)
    (ht4 : TermBelow 800 t4) (ht5 : TermBelow 800 t5) :
    Prov Γ (((((F.subst 906 t1).subst 907 t2).subst 908 t3).subst 909 t4).subst 910 t5) := by
  have h1 := allE 906 t1 (.all 907 (.all 908 (.all 909 (.all 910 F))))
    (safe_of_boundIn_below (allBoundIn_all (lo := 800) (hi := 911) (by omega) (by omega)
      (allBoundIn_all (lo := 800) (hi := 911) (by omega) (by omega)
        (allBoundIn_all (lo := 800) (hi := 911) (by omega) (by omega)
          (allBoundIn_all (lo := 800) (hi := 911) (by omega) (by omega)
            (allBoundIn_mono (by omega) (by omega) hB))))) ht1)
    (ofDerives (Γ := Γ) h)
  simp only [Form.subst, show (907 : Nat) ≠ 906 by omega, show (908 : Nat) ≠ 906 by omega,
    show (909 : Nat) ≠ 906 by omega, show (910 : Nat) ≠ 906 by omega, ↓reduceIte] at h1
  have h2 := allE 907 t2 (.all 908 (.all 909 (.all 910 (F.subst 906 t1))))
    (safe_of_boundIn_below (allBoundIn_all (lo := 800) (hi := 911) (by omega) (by omega)
      (allBoundIn_all (lo := 800) (hi := 911) (by omega) (by omega)
        (allBoundIn_all (lo := 800) (hi := 911) (by omega) (by omega)
          (fun y hy => by rw [boundVars_subst] at hy; exact allBoundIn_mono (by omega) (by omega) hB y hy)))) ht2) h1
  simp only [Form.subst, show (908 : Nat) ≠ 907 by omega, show (909 : Nat) ≠ 907 by omega,
    show (910 : Nat) ≠ 907 by omega, ↓reduceIte] at h2
  have h3 := allE 908 t3 (.all 909 (.all 910 ((F.subst 906 t1).subst 907 t2)))
    (safe_of_boundIn_below (allBoundIn_all (lo := 800) (hi := 911) (by omega) (by omega)
      (allBoundIn_all (lo := 800) (hi := 911) (by omega) (by omega)
        (fun y hy => by rw [boundVars_subst, boundVars_subst] at hy; exact allBoundIn_mono (by omega) (by omega) hB y hy))) ht3) h2
  simp only [Form.subst, show (909 : Nat) ≠ 908 by omega, show (910 : Nat) ≠ 908 by omega, ↓reduceIte] at h3
  have h4 := allE 909 t4 (.all 910 (((F.subst 906 t1).subst 907 t2).subst 908 t3))
    (safe_of_boundIn_below (allBoundIn_all (lo := 800) (hi := 911) (by omega) (by omega)
      (fun y hy => by rw [boundVars_subst, boundVars_subst, boundVars_subst] at hy; exact allBoundIn_mono (by omega) (by omega) hB y hy)) ht4) h3
  simp only [Form.subst, show (910 : Nat) ≠ 909 by omega, ↓reduceIte] at h4
  exact allE 910 t5 ((((F.subst 906 t1).subst 907 t2).subst 908 t3).subst 909 t4)
    (safe_of_boundIn_below (fun y hy => by
      rw [boundVars_subst, boundVars_subst, boundVars_subst, boundVars_subst] at hy; exact hB y hy) ht5) h4

/-- `AllFreeOut lo hi f` says every free variable of `f` lies outside `[lo, hi)`. -/
def AllFreeOut (lo hi : Nat) (f : Form) : Prop := ∀ x ∈ f.freeVars, x < lo ∨ hi ≤ x

theorem allFreeOut_not_mem {lo hi x : Nat} {f : Form} (hf : AllFreeOut lo hi f)
    (h1 : lo ≤ x) (h2 : x < hi) : x ∉ f.freeVars := fun hm => by
  rcases hf x hm with h | h <;> omega
theorem allFreeOut_eq {lo hi : Nat} {a b : Term} (ha : TermOutside lo hi a) (hb : TermOutside lo hi b) :
    AllFreeOut lo hi (.eq a b) := fun x hx => by
  simp only [Form.freeVars, List.mem_append] at hx; rcases hx with h | h; exact ha x h; exact hb x h
theorem allFreeOut_lt {lo hi : Nat} {a b : Term} (ha : TermOutside lo hi a) (hb : TermOutside lo hi b) :
    AllFreeOut lo hi (.lt a b) := fun x hx => by
  simp only [Form.freeVars, List.mem_append] at hx; rcases hx with h | h; exact ha x h; exact hb x h
theorem allFreeOut_neg {lo hi : Nat} {a : Form} (ha : AllFreeOut lo hi a) : AllFreeOut lo hi (.neg a) := ha
theorem allFreeOut_imp {lo hi : Nat} {a b : Form} (ha : AllFreeOut lo hi a) (hb : AllFreeOut lo hi b) :
    AllFreeOut lo hi (.imp a b) := fun x hx => by
  simp only [Form.freeVars, List.mem_append] at hx; rcases hx with h | h; exact ha x h; exact hb x h
theorem allFreeOut_and {lo hi : Nat} {a b : Form} (ha : AllFreeOut lo hi a) (hb : AllFreeOut lo hi b) :
    AllFreeOut lo hi (.and a b) := allFreeOut_neg (allFreeOut_imp ha (allFreeOut_neg hb))
theorem allFreeOut_or {lo hi : Nat} {a b : Form} (ha : AllFreeOut lo hi a) (hb : AllFreeOut lo hi b) :
    AllFreeOut lo hi (.or a b) := allFreeOut_imp (allFreeOut_neg ha) hb
theorem allFreeOut_horn {lo hi : Nat} {body : HornBody} (hv : body.Valid []) {t : Term}
    (ht : TermOutside lo hi t) : AllFreeOut lo hi (hornDerivable body t) := fun x hx =>
  ht x (hornDerivable_freeVars hv t x hx)
theorem allFreeOut_ex_eq {lo hi x : Nat} {a : Form}
    (ha : ∀ z ∈ a.freeVars, z = x ∨ z < lo ∨ hi ≤ z) : AllFreeOut lo hi (.ex x a) := fun z hz => by
  simp only [Form.ex, Form.freeVars, List.mem_filter, bne_iff_ne, ne_eq] at hz
  rcases ha z hz.1 with rfl | h; exact absurd rfl hz.2; exact h
theorem allFreeOut_ex2 {lo hi x y : Nat} {a : Form}
    (ha : ∀ z ∈ a.freeVars, z = x ∨ z = y ∨ z < lo ∨ hi ≤ z) : AllFreeOut lo hi (.ex x (.ex y a)) :=
  allFreeOut_ex_eq fun z hz => by
    simp only [Form.ex, Form.freeVars, List.mem_filter, bne_iff_ne, ne_eq] at hz
    rcases ha z hz.1 with rfl | rfl | h; exact Or.inl rfl; exact absurd rfl hz.2; exact Or.inr h
theorem allFreeOut_ex4 {lo hi x1 x2 x3 x4 : Nat} {a : Form}
    (ha : ∀ z ∈ a.freeVars, z = x1 ∨ z = x2 ∨ z = x3 ∨ z = x4 ∨ z < lo ∨ hi ≤ z) :
    AllFreeOut lo hi (.ex x1 (.ex x2 (.ex x3 (.ex x4 a)))) :=
  allFreeOut_ex2 fun z hz => by
    simp only [Form.ex, Form.freeVars, List.mem_filter, bne_iff_ne, ne_eq] at hz
    rcases ha z hz.1.1 with rfl | rfl | rfl | rfl | h
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact absurd rfl hz.2
    · exact absurd rfl hz.1.2
    · exact Or.inr (Or.inr h)

/-! ## 6. `IsRawE0` Intro / Elim -/

theorem isRawE0_congr {Γ : List Form} {a b : Term}
    (ha : TermBelow 800 a) (hb : TermBelow 800 b)
    (heq : Prov Γ (.eq a b)) (h : Prov Γ (IsRawE0 a)) : Prov Γ (IsRawE0 b) :=
  hornDerivable_congr rawE0Body_valid ha hb heq h

theorem rawE0_eval_subst (t : Term) :
    (rawE0Body.eval (hornDerivable rawE0Body)).subst hornV t =
    .or (.eq t zeroO)
        (.ex hv0 (.ex hv1 (.and (.eq t (consO (.var hv0) (.var hv1)))
                                (.and (IsRawE0 (.var hv0)) (IsRawE0 (.var hv1)))))) := by
  simp only [rawE0Body, HornBody.eval, form_subst_or, form_subst_and,
    form_subst_ex_ne (show hv0 ≠ hornV by omega), form_subst_ex_ne (show hv1 ≠ hornV by omega),
    Form.subst, Term.subst, consO_subst, ↓reduceIte,
    show hv0 ≠ hornV by omega, show hv1 ≠ hornV by omega]
  rfl

theorem isRawE0_zero {Γ : List Form} : Prov Γ (IsRawE0 zeroO) := by
  refine horn_intro rawE0Body_valid (termBelow_zeroO 800) ?_
  rw [rawE0_eval_subst]
  exact orIL (eqRefl zeroO)

theorem isRawE0_cons_closed :
    Derives (.all 906 (.all 907 (.imp (IsRawE0 (.var 906)) (.imp (IsRawE0 (.var 907))
      (IsRawE0 (consO (.var 906) (.var 907))))))) := by
  refine allI 906 (freshInCtx_nil _) (allI 907 (freshInCtx_nil _) (impI (impI ?_)))
  refine horn_intro_out rawE0Body_valid (termOutside_consO (termOutside_var_ge (by omega)) (termOutside_var_ge (by omega))) ?_
  rw [rawE0_eval_subst]
  refine orIR (exI hv0 (.var 906) _ (safe_of_boundIn_outside (allBoundIn_ex (by omega) (by omega)
    (allBoundIn_and (allBoundIn_eq _ _ _ _) (allBoundIn_and (hornDerivable_boundIn rawE0Body_valid _)
      (hornDerivable_boundIn rawE0Body_valid _)))) (termOutside_var_ge (by omega))) ?_)
  simp only [form_subst_ex_ne (show hv1 ≠ hv0 by omega), form_subst_and, Form.subst,
    consO_subst, isRawE0_subst (x := hv0) (Or.inl (by omega)), Term.subst, ↓reduceIte,
    show (906 : Nat) ≠ hv0 by omega, show (907 : Nat) ≠ hv0 by omega, show hv1 ≠ hv0 by omega]
  refine exI hv1 (.var 907) _ (safe_of_boundIn_outside (allBoundIn_and (allBoundIn_eq _ _ _ _)
    (allBoundIn_and (hornDerivable_boundIn rawE0Body_valid _) (hornDerivable_boundIn rawE0Body_valid _)))
    (termOutside_var_ge (by omega))) ?_
  simp only [form_subst_and, Form.subst, consO_subst, isRawE0_subst (x := hv1) (Or.inl (by omega)),
    Term.subst, ↓reduceIte, show (906 : Nat) ≠ hv1 by omega, show (907 : Nat) ≠ hv1 by omega]
  exact andI (eqRefl _) (andI (weakHead assumeHead) assumeHead)

theorem isRawE0_cons {Γ : List Form} {e r : Term}
    (he : TermBelow 800 e) (hr : TermBelow 800 r)
    (h1 : Prov Γ (IsRawE0 e)) (h2 : Prov Γ (IsRawE0 r)) :
    Prov Γ (IsRawE0 (consO e r)) := by
  have h := inst2 (Γ := Γ) isRawE0_cons_closed
    (allBoundIn_imp (hornDerivable_boundIn rawE0Body_valid _)
      (allBoundIn_imp (hornDerivable_boundIn rawE0Body_valid _) (hornDerivable_boundIn rawE0Body_valid _)))
    he hr
  simp only [Form.subst, isRawE0_subst (x := 906) (Or.inr (by omega)),
    isRawE0_subst (x := 907) (Or.inr (by omega)), consO_subst, Term.subst, ↓reduceIte,
    term_subst_of_not_free e 907 r (termBelow_not_mem he (by omega))] at h
  exact impE (impE h h1) h2

theorem isRawE0_elim {Γ : List Form} {a : Term} (ha : TermBelow 800 a)
    (h : Prov Γ (IsRawE0 a)) :
    Prov Γ (.or (.eq a zeroO)
      (.ex hv0 (.ex hv1 (.and (.eq a (consO (.var hv0) (.var hv1)))
                              (.and (IsRawE0 (.var hv0)) (IsRawE0 (.var hv1))))))) := by
  have he := horn_elim rawE0Body_valid ha h
  rw [rawE0_eval_subst] at he
  exact he

/-! ## 7. `CmpO` Intro / Elim & Total Order Theory -/

theorem cmp_eval_subst (t : Term) :
    (cmpBody.eval (hornDerivable cmpBody)).subst hornV t =
    .or (.eq t (pair3T zeroO zeroO (.succ .zero)))
    (.or (.ex hv0 (.ex hv1 (.eq t (pair3T zeroO (consO (.var hv0) (.var hv1)) .zero))))
    (.or (.ex hv0 (.ex hv1 (.eq t (pair3T (consO (.var hv0) (.var hv1)) zeroO (.succ (.succ .zero))))))
         (.ex hv0 (.ex hv1 (.ex hv2 (.ex hv3 (.ex hv4
           (.and (.eq t (pair3T (consO (.var hv0) (.var hv1)) (consO (.var hv2) (.var hv3)) (.var hv4)))
             (.or (.and (.eq (.var hv4) .zero) (LtO (.var hv0) (.var hv2)))
             (.or (.and (.eq (.var hv4) (.succ (.succ .zero))) (GtO (.var hv0) (.var hv2)))
                  (.and (EqO (.var hv0) (.var hv2)) (CmpO (.var hv1) (.var hv3) (.var hv4))))))))))))) := by
  simp only [cmpBody, HornBody.eval, form_subst_or, form_subst_and,
    form_subst_ex_ne (show hv0 ≠ hornV by omega), form_subst_ex_ne (show hv1 ≠ hornV by omega),
    form_subst_ex_ne (show hv2 ≠ hornV by omega), form_subst_ex_ne (show hv3 ≠ hornV by omega),
    form_subst_ex_ne (show hv4 ≠ hornV by omega),
    Form.subst, Term.subst, pair3T_subst, consO_subst, ↓reduceIte,
    show hv0 ≠ hornV by omega, show hv1 ≠ hornV by omega, show hv2 ≠ hornV by omega,
    show hv3 ≠ hornV by omega, show hv4 ≠ hornV by omega]
  rfl

theorem cmpO_congr {Γ : List Form} {a1 b1 r1 a2 b2 r2 : Term}
    (ha1 : TermBelow 800 a1) (hb1 : TermBelow 800 b1) (hr1 : TermBelow 800 r1)
    (ha2 : TermBelow 800 a2) (hb2 : TermBelow 800 b2) (hr2 : TermBelow 800 r2)
    (ha : Prov Γ (.eq a1 a2)) (hb : Prov Γ (.eq b1 b2)) (hr : Prov Γ (.eq r1 r2))
    (h : Prov Γ (CmpO a1 b1 r1)) : Prov Γ (CmpO a2 b2 r2) :=
  hornDerivable_congr cmpBody_valid (termBelow_pair3T ha1 hb1 hr1) (termBelow_pair3T ha2 hb2 hr2)
    (pair3_congr ha hb hr) h

theorem cmpO_zero_zero {Γ : List Form} : Prov Γ (EqO zeroO zeroO) := by
  refine horn_intro cmpBody_valid (termBelow_pair3T (termBelow_zeroO 800) (termBelow_zeroO 800) (termBelow_succ (termBelow_zeroO 800))) ?_
  rw [cmp_eval_subst]
  exact orIL (eqRefl _)

theorem cmpO_zero_cons_closed :
    Derives (.all 906 (.all 907 (LtO zeroO (consO (.var 906) (.var 907))))) := by
  refine allI 906 (freshInCtx_nil _) (allI 907 (freshInCtx_nil _) ?_)
  refine horn_intro_out cmpBody_valid (termOutside_pair3T (termOutside_zero _ _)
    (termOutside_consO (termOutside_var_ge (by omega)) (termOutside_var_ge (by omega))) (termOutside_zero _ _)) ?_
  rw [cmp_eval_subst]
  refine orIR (orIL (exI hv0 (.var 906) _ (Or.inr ⟨by simp [Term.vars], trivial⟩) ?_))
  simp only [form_subst_ex_ne (show hv1 ≠ hv0 by omega), Form.subst, pair3T_subst, consO_subst,
    Term.subst, ↓reduceIte,
    show (906 : Nat) ≠ hv0 by omega, show (907 : Nat) ≠ hv0 by omega, show hv1 ≠ hv0 by omega]
  refine exI hv1 (.var 907) _ trivial ?_
  simp only [Form.subst, pair3T_subst, consO_subst, Term.subst, ↓reduceIte,
    show (906 : Nat) ≠ hv1 by omega, show (907 : Nat) ≠ hv1 by omega]
  exact eqRefl _

theorem cmpO_zero_cons {Γ : List Form} {e r : Term} (he : TermBelow 800 e) (hr : TermBelow 800 r) :
    Prov Γ (LtO zeroO (consO e r)) := by
  have h := inst2 (Γ := Γ) cmpO_zero_cons_closed (hornDerivable_boundIn cmpBody_valid _) he hr
  simp only [cmpO_subst (x := 906) (Or.inr (by omega)),
    cmpO_subst (x := 907) (Or.inr (by omega)),
    consO_subst, Term.subst, ↓reduceIte,
    term_subst_of_not_free e 907 r (termBelow_not_mem he (by omega))] at h
  exact h

theorem cmpO_cons_zero_closed :
    Derives (.all 906 (.all 907 (GtO (consO (.var 906) (.var 907)) zeroO))) := by
  refine allI 906 (freshInCtx_nil _) (allI 907 (freshInCtx_nil _) ?_)
  refine horn_intro_out cmpBody_valid (termOutside_pair3T
    (termOutside_consO (termOutside_var_ge (by omega)) (termOutside_var_ge (by omega)))
    (termOutside_zero _ _) (termOutside_succ (termOutside_succ (termOutside_zero _ _)))) ?_
  rw [cmp_eval_subst]
  refine orIR (orIR (orIL (exI hv0 (.var 906) _ (Or.inr ⟨by simp [Term.vars], trivial⟩) ?_)))
  simp only [form_subst_ex_ne (show hv1 ≠ hv0 by omega), Form.subst, pair3T_subst, consO_subst,
    Term.subst, ↓reduceIte,
    show (906 : Nat) ≠ hv0 by omega, show (907 : Nat) ≠ hv0 by omega, show hv1 ≠ hv0 by omega]
  refine exI hv1 (.var 907) _ trivial ?_
  simp only [Form.subst, pair3T_subst, consO_subst, Term.subst, ↓reduceIte,
    show (906 : Nat) ≠ hv1 by omega, show (907 : Nat) ≠ hv1 by omega]
  exact eqRefl _

theorem cmpO_cons_zero {Γ : List Form} {e r : Term} (he : TermBelow 800 e) (hr : TermBelow 800 r) :
    Prov Γ (GtO (consO e r) zeroO) := by
  have h := inst2 (Γ := Γ) cmpO_cons_zero_closed (hornDerivable_boundIn cmpBody_valid _) he hr
  simp only [cmpO_subst (x := 906) (Or.inr (by omega)),
    cmpO_subst (x := 907) (Or.inr (by omega)),
    consO_subst, Term.subst, ↓reduceIte,
    term_subst_of_not_free e 907 r (termBelow_not_mem he (by omega))] at h
  exact h

theorem cmpO_cons_cons_closed :
    Derives (.all 906 (.all 907 (.all 908 (.all 909 (.all 910
      (.imp (.or (.and (.eq (.var 910) .zero) (LtO (.var 906) (.var 908)))
            (.or (.and (.eq (.var 910) (.succ (.succ .zero))) (GtO (.var 906) (.var 908)))
                 (.and (EqO (.var 906) (.var 908)) (CmpO (.var 907) (.var 909) (.var 910)))))
            (CmpO (consO (.var 906) (.var 907)) (consO (.var 908) (.var 909)) (.var 910)))))))) := by
  refine allI 906 (freshInCtx_nil _) (allI 907 (freshInCtx_nil _) (allI 908 (freshInCtx_nil _)
    (allI 909 (freshInCtx_nil _) (allI 910 (freshInCtx_nil _) (impI ?_)))))
  let t := pair3T (consO (.var 906) (.var 907)) (consO (.var 908) (.var 909)) (.var 910)
  refine horn_intro_out cmpBody_valid (termOutside_pair3T
    (termOutside_consO (termOutside_var_ge (by omega)) (termOutside_var_ge (by omega)))
    (termOutside_consO (termOutside_var_ge (by omega)) (termOutside_var_ge (by omega)))
    (termOutside_var_ge (by omega))) ?_
  rw [cmp_eval_subst]
  have hBinner : ∀ a b c d e : Term, AllBoundIn 800 906
      (.and (.eq t (pair3T (consO a b) (consO c d) e))
        (.or (.and (.eq e .zero) (LtO a c))
        (.or (.and (.eq e (.succ (.succ .zero))) (GtO a c))
             (.and (EqO a c) (CmpO b d e))))) := fun _ _ _ _ _ =>
    allBoundIn_and (allBoundIn_eq _ _ _ _)
      (allBoundIn_or (allBoundIn_and (allBoundIn_eq _ _ _ _) (hornDerivable_boundIn cmpBody_valid _))
        (allBoundIn_or (allBoundIn_and (allBoundIn_eq _ _ _ _) (hornDerivable_boundIn cmpBody_valid _))
          (allBoundIn_and (hornDerivable_boundIn cmpBody_valid _) (hornDerivable_boundIn cmpBody_valid _))))
  refine orIR (orIR (orIR ?_))
  refine exI hv0 (.var 906) _ (safe_of_boundIn_outside (allBoundIn_ex (by omega) (by omega)
    (allBoundIn_ex (by omega) (by omega) (allBoundIn_ex (by omega) (by omega) (allBoundIn_ex (by omega) (by omega) (hBinner _ _ _ _ _))))) (termOutside_var_ge (by omega))) ?_
  simp only [form_subst_ex_ne (show hv1 ≠ hv0 by omega), form_subst_ex_ne (show hv2 ≠ hv0 by omega),
    form_subst_ex_ne (show hv3 ≠ hv0 by omega), form_subst_ex_ne (show hv4 ≠ hv0 by omega),
    form_subst_and, form_subst_or, Form.subst, pair3T_subst, consO_subst,
    cmpO_subst (x := hv0) (Or.inl (by omega)), Term.subst, ↓reduceIte,
    show (906 : Nat) ≠ hv0 by omega, show (907 : Nat) ≠ hv0 by omega, show (908 : Nat) ≠ hv0 by omega,
    show (909 : Nat) ≠ hv0 by omega, show (910 : Nat) ≠ hv0 by omega,
    show hv1 ≠ hv0 by omega, show hv2 ≠ hv0 by omega, show hv3 ≠ hv0 by omega, show hv4 ≠ hv0 by omega]
  refine exI hv1 (.var 907) _ (safe_of_boundIn_outside (allBoundIn_ex (by omega) (by omega)
    (allBoundIn_ex (by omega) (by omega) (allBoundIn_ex (by omega) (by omega) (hBinner _ _ _ _ _)))) (termOutside_var_ge (by omega))) ?_
  simp only [form_subst_ex_ne (show hv2 ≠ hv1 by omega), form_subst_ex_ne (show hv3 ≠ hv1 by omega),
    form_subst_ex_ne (show hv4 ≠ hv1 by omega), form_subst_and, form_subst_or, Form.subst,
    pair3T_subst, consO_subst, cmpO_subst (x := hv1) (Or.inl (by omega)), Term.subst, ↓reduceIte,
    show (906 : Nat) ≠ hv1 by omega, show (907 : Nat) ≠ hv1 by omega, show (908 : Nat) ≠ hv1 by omega,
    show (909 : Nat) ≠ hv1 by omega, show (910 : Nat) ≠ hv1 by omega,
    show hv2 ≠ hv1 by omega, show hv3 ≠ hv1 by omega, show hv4 ≠ hv1 by omega]
  refine exI hv2 (.var 908) _ (safe_of_boundIn_outside (allBoundIn_ex (by omega) (by omega)
    (allBoundIn_ex (by omega) (by omega) (hBinner _ _ _ _ _))) (termOutside_var_ge (by omega))) ?_
  simp only [form_subst_ex_ne (show hv3 ≠ hv2 by omega), form_subst_ex_ne (show hv4 ≠ hv2 by omega),
    form_subst_and, form_subst_or, Form.subst, pair3T_subst, consO_subst,
    cmpO_subst (x := hv2) (Or.inl (by omega)), Term.subst, ↓reduceIte,
    show (906 : Nat) ≠ hv2 by omega, show (907 : Nat) ≠ hv2 by omega, show (908 : Nat) ≠ hv2 by omega,
    show (909 : Nat) ≠ hv2 by omega, show (910 : Nat) ≠ hv2 by omega,
    show hv3 ≠ hv2 by omega, show hv4 ≠ hv2 by omega]
  refine exI hv3 (.var 909) _ (safe_of_boundIn_outside (allBoundIn_ex (by omega) (by omega) (hBinner _ _ _ _ _)) (termOutside_var_ge (by omega))) ?_
  simp only [form_subst_ex_ne (show hv4 ≠ hv3 by omega), form_subst_and, form_subst_or, Form.subst,
    pair3T_subst, consO_subst, cmpO_subst (x := hv3) (Or.inl (by omega)), Term.subst, ↓reduceIte,
    show (906 : Nat) ≠ hv3 by omega, show (907 : Nat) ≠ hv3 by omega, show (908 : Nat) ≠ hv3 by omega,
    show (909 : Nat) ≠ hv3 by omega, show (910 : Nat) ≠ hv3 by omega, show hv4 ≠ hv3 by omega]
  refine exI hv4 (.var 910) _ (safe_of_boundIn_outside (hBinner _ _ _ _ _) (termOutside_var_ge (by omega))) ?_
  simp only [form_subst_and, form_subst_or, Form.subst, pair3T_subst, consO_subst,
    cmpO_subst (x := hv4) (Or.inl (by omega)), Term.subst, ↓reduceIte,
    show (906 : Nat) ≠ hv4 by omega, show (907 : Nat) ≠ hv4 by omega, show (908 : Nat) ≠ hv4 by omega,
    show (909 : Nat) ≠ hv4 by omega, show (910 : Nat) ≠ hv4 by omega]
  exact andI (eqRefl _) assumeHead

theorem cmpO_cons_cons {Γ : List Form} {e1 r1 e2 r2 res : Term}
    (he1 : TermBelow 800 e1) (hr1 : TermBelow 800 r1)
    (he2 : TermBelow 800 e2) (hr2 : TermBelow 800 r2) (hres : TermBelow 800 res)
    (h : Prov Γ (.or (.and (.eq res .zero) (LtO e1 e2))
                (.or (.and (.eq res (.succ (.succ .zero))) (GtO e1 e2))
                     (.and (EqO e1 e2) (CmpO r1 r2 res))))) :
    Prov Γ (CmpO (consO e1 r1) (consO e2 r2) res) := by
  have hi := inst5 (Γ := Γ) cmpO_cons_cons_closed
    (allBoundIn_imp
      (allBoundIn_or (allBoundIn_and (allBoundIn_eq _ _ _ _) (hornDerivable_boundIn cmpBody_valid _))
        (allBoundIn_or (allBoundIn_and (allBoundIn_eq _ _ _ _) (hornDerivable_boundIn cmpBody_valid _))
          (allBoundIn_and (hornDerivable_boundIn cmpBody_valid _) (hornDerivable_boundIn cmpBody_valid _))))
      (hornDerivable_boundIn cmpBody_valid _))
    he1 hr1 he2 hr2 hres
  simp only [Form.subst, form_subst_or, form_subst_and, consO_subst, Term.subst, ↓reduceIte,
    show (907 : Nat) ≠ 906 by omega, show (908 : Nat) ≠ 906 by omega,
    show (909 : Nat) ≠ 906 by omega, show (910 : Nat) ≠ 906 by omega,
    show (908 : Nat) ≠ 907 by omega, show (909 : Nat) ≠ 907 by omega, show (910 : Nat) ≠ 907 by omega,
    show (909 : Nat) ≠ 908 by omega, show (910 : Nat) ≠ 908 by omega, show (910 : Nat) ≠ 909 by omega,
    cmpO_subst (x := 906) (Or.inr (by omega)),
    cmpO_subst (x := 907) (Or.inr (by omega)),
    cmpO_subst (x := 908) (Or.inr (by omega)),
    cmpO_subst (x := 909) (Or.inr (by omega)),
    cmpO_subst (x := 910) (Or.inr (by omega)),
    term_subst_of_not_free e1 907 _ (termBelow_not_mem he1 (by omega)),
    term_subst_of_not_free e1 908 _ (termBelow_not_mem he1 (by omega)),
    term_subst_of_not_free e1 909 _ (termBelow_not_mem he1 (by omega)),
    term_subst_of_not_free e1 910 _ (termBelow_not_mem he1 (by omega)),
    term_subst_of_not_free r1 908 _ (termBelow_not_mem hr1 (by omega)),
    term_subst_of_not_free r1 909 _ (termBelow_not_mem hr1 (by omega)),
    term_subst_of_not_free r1 910 _ (termBelow_not_mem hr1 (by omega)),
    term_subst_of_not_free e2 909 _ (termBelow_not_mem he2 (by omega)),
    term_subst_of_not_free e2 910 _ (termBelow_not_mem he2 (by omega)),
    term_subst_of_not_free r2 910 _ (termBelow_not_mem hr2 (by omega))] at hi
  exact impE hi h

/-- Closed inversion of `CmpO`. -/
theorem cmpO_elim_closed :
    Derives (.all 906 (.all 907 (.all 908 (.imp (CmpO (.var 906) (.var 907) (.var 908))
      (.or (.and (.and (.eq (.var 906) zeroO) (.eq (.var 907) zeroO)) (.eq (.var 908) (.succ .zero)))
      (.or (.and (.eq (.var 906) zeroO) (.and (.ex hv0 (.ex hv1 (.eq (.var 907) (consO (.var hv0) (.var hv1))))) (.eq (.var 908) .zero)))
      (.or (.and (.ex hv0 (.ex hv1 (.eq (.var 906) (consO (.var hv0) (.var hv1))))) (.and (.eq (.var 907) zeroO) (.eq (.var 908) (.succ (.succ .zero)))))
           (.ex hv0 (.ex hv1 (.ex hv2 (.ex hv3
             (.and (.eq (.var 906) (consO (.var hv0) (.var hv1)))
             (.and (.eq (.var 907) (consO (.var hv2) (.var hv3)))
               (.or (.and (.eq (.var 908) .zero) (LtO (.var hv0) (.var hv2)))
               (.or (.and (.eq (.var 908) (.succ (.succ .zero))) (GtO (.var hv0) (.var hv2)))
                    (.and (EqO (.var hv0) (.var hv2)) (CmpO (.var hv1) (.var hv3) (.var 908)))))))))))))))))) := by
  refine allI 906 (freshInCtx_nil _) (allI 907 (freshInCtx_nil _) (allI 908 (freshInCtx_nil _) (impI ?_)))
  have hRaw := horn_elim_out (Γ := [CmpO (.var 906) (.var 907) (.var 908)]) cmpBody_valid
    (t := pair3T (.var 906) (.var 907) (.var 908))
    (termOutside_pair3T (termOutside_var_ge (by omega)) (termOutside_var_ge (by omega)) (termOutside_var_ge (by omega)))
    assumeHead
  rw [cmp_eval_subst] at hRaw
  let G := Form.or (.and (.and (.eq (.var 906) zeroO) (.eq (.var 907) zeroO)) (.eq (.var 908) (.succ .zero)))
    (.or (.and (.eq (.var 906) zeroO) (.and (.ex hv0 (.ex hv1 (.eq (.var 907) (consO (.var hv0) (.var hv1))))) (.eq (.var 908) .zero)))
    (.or (.and (.ex hv0 (.ex hv1 (.eq (.var 906) (consO (.var hv0) (.var hv1))))) (.and (.eq (.var 907) zeroO) (.eq (.var 908) (.succ (.succ .zero)))))
         (.ex hv0 (.ex hv1 (.ex hv2 (.ex hv3
           (.and (.eq (.var 906) (consO (.var hv0) (.var hv1)))
           (.and (.eq (.var 907) (consO (.var hv2) (.var hv3)))
             (.or (.and (.eq (.var 908) .zero) (LtO (.var hv0) (.var hv2)))
             (.or (.and (.eq (.var 908) (.succ (.succ .zero))) (GtO (.var hv0) (.var hv2)))
                  (.and (EqO (.var hv0) (.var hv2)) (CmpO (.var hv1) (.var hv3) (.var 908)))))))))))))
  have hGout : AllFreeOut 800 906 G :=
    allFreeOut_or
      (allFreeOut_and (allFreeOut_and (allFreeOut_eq (termOutside_var_ge (by omega)) (termOutside_zero _ _))
                                      (allFreeOut_eq (termOutside_var_ge (by omega)) (termOutside_zero _ _)))
                      (allFreeOut_eq (termOutside_var_ge (by omega)) (termOutside_succ (termOutside_zero _ _))))
    (allFreeOut_or
      (allFreeOut_and (allFreeOut_eq (termOutside_var_ge (by omega)) (termOutside_zero _ _))
        (allFreeOut_and (allFreeOut_ex2 fun z hz => by
          simp only [Form.freeVars, List.mem_append, consO_vars, Term.vars, List.mem_singleton] at hz; omega)
          (allFreeOut_eq (termOutside_var_ge (by omega)) (termOutside_zero _ _))))
    (allFreeOut_or
      (allFreeOut_and (allFreeOut_ex2 fun z hz => by
        simp only [Form.freeVars, List.mem_append, consO_vars, Term.vars, List.mem_singleton] at hz; omega)
        (allFreeOut_and (allFreeOut_eq (termOutside_var_ge (by omega)) (termOutside_zero _ _))
                        (allFreeOut_eq (termOutside_var_ge (by omega)) (termOutside_succ (termOutside_succ (termOutside_zero _ _))))))
      (allFreeOut_ex4 fun z hz => by
        simp only [Form.and, Form.or, Form.freeVars, List.mem_append, consO_vars, Term.vars, List.mem_singleton] at hz
        rcases hz with h1 | (h2 | ((h3 | h4) | ((h5 | h6) | (h7 | h8))))
        · omega
        · omega
        · rcases h3 with rfl | h; omega; exact nomatch h
        · have := hornDerivable_freeVars cmpBody_valid _ z h4
          simp only [pair3T_vars, Term.vars, List.mem_singleton, List.not_mem_nil, or_false] at this; omega
        · rcases h5 with rfl | h; omega; exact nomatch h
        · have := hornDerivable_freeVars cmpBody_valid _ z h6
          simp only [pair3T_vars, Term.vars, List.mem_singleton, List.not_mem_nil, or_false] at this; omega
        · have := hornDerivable_freeVars cmpBody_valid _ z h7
          simp only [pair3T_vars, Term.vars, List.mem_singleton, List.not_mem_nil, or_false] at this; omega
        · have := hornDerivable_freeVars cmpBody_valid _ z h8
          simp only [pair3T_vars, Term.vars, List.mem_singleton] at this; omega)))
  have hBaseNF : ∀ u, 800 ≤ u → u < 906 → FreshInCtx u [CmpO (.var 906) (.var 907) (.var 908)] := fun u hu1 hu2 =>
    freshInCtx_cons (allFreeOut_not_mem (allFreeOut_horn cmpBody_valid
      (termOutside_pair3T (termOutside_var_ge (by omega)) (termOutside_var_ge (by omega)) (termOutside_var_ge (by omega)))) hu1 hu2)
      (freshInCtx_nil _)
  refine orE4 hRaw (orIL (pair3_inj assumeHead)) ?_ ?_ ?_
  · refine exE2 hv0 hv1
      (freshInCtx_cons (not_mem_freeVars_ex_self hv0 _) (hBaseNF hv0 (by omega) (by omega)))
      (freshInCtx_cons (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex_self hv1 _))) (hBaseNF hv1 (by omega) (by omega)))
      (allFreeOut_not_mem hGout (by omega) (by omega)) (allFreeOut_not_mem hGout (by omega) (by omega)) assumeHead ?_
    refine (fun hp => orIR (orIL (andI (andEL (andEL hp)) (andI (exI_self hv0 _ (exI_self hv1 _ (andER (andEL hp)))) (andER hp)))))
      (pair3_inj assumeHead)
  · refine exE2 hv0 hv1
      (freshInCtx_cons (not_mem_freeVars_ex_self hv0 _) (hBaseNF hv0 (by omega) (by omega)))
      (freshInCtx_cons (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex_self hv1 _))) (hBaseNF hv1 (by omega) (by omega)))
      (allFreeOut_not_mem hGout (by omega) (by omega)) (allFreeOut_not_mem hGout (by omega) (by omega)) assumeHead ?_
    refine (fun hp => orIR (orIR (orIL (andI (exI_self hv0 _ (exI_self hv1 _ (andEL (andEL hp)))) (andI (andER (andEL hp)) (andER hp))))))
      (pair3_inj assumeHead)
  · refine exE5 hv0 hv1 hv2 hv3 hv4
      (freshInCtx_cons (not_mem_freeVars_ex_self hv0 _) (hBaseNF hv0 (by omega) (by omega)))
      (freshInCtx_cons (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex_self hv1 _))) (hBaseNF hv1 (by omega) (by omega)))
      (freshInCtx_cons (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex_self hv2 _))))) (hBaseNF hv2 (by omega) (by omega)))
      (freshInCtx_cons (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex_self hv3 _))))))) (hBaseNF hv3 (by omega) (by omega)))
      (freshInCtx_cons (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex_self hv4 _))))))))) (hBaseNF hv4 (by omega) (by omega)))
      (allFreeOut_not_mem hGout (by omega) (by omega)) (allFreeOut_not_mem hGout (by omega) (by omega))
      (allFreeOut_not_mem hGout (by omega) (by omega)) (allFreeOut_not_mem hGout (by omega) (by omega))
      (allFreeOut_not_mem hGout (by omega) (by omega)) assumeHead ?_
    refine orIR (orIR (orIR (exI_self hv0 _ (exI_self hv1 _ (exI_self hv2 _ (exI_self hv3 _
      (andI (andEL (andEL (pair3_inj (andEL assumeHead))))
        (andI (andER (andEL (pair3_inj (andEL assumeHead)))) ?_))))))))
    refine orE3 (andER assumeHead) ?_ ?_ ?_
    · exact orIL (andI (eqTrans (andER (pair3_inj (andEL (weakHead assumeHead)))) (andEL assumeHead)) (andER assumeHead))
    · exact orIR (orIL (andI (eqTrans (andER (pair3_inj (andEL (weakHead assumeHead)))) (andEL assumeHead)) (andER assumeHead)))
    · refine orIR (orIR (andI (andEL assumeHead) ?_))
      have hEq : (CmpO (.var hv1) (.var hv3) (.var hv4)).subst hv4 (.var 908) =
          CmpO (.var hv1) (.var hv3) (.var 908) := by
        simp only [cmpO_subst (x := hv4) (Or.inl (by omega)), Term.subst, ↓reduceIte,
          show hv1 ≠ hv4 by omega, show hv3 ≠ hv4 by omega]
      rw [← hEq]
      refine eqSubstCtx hv4 (.var hv4) (.var 908) (CmpO (.var hv1) (.var hv3) (.var hv4))
        (safe_self hv4 _)
        (safe_of_boundIn_outside (hornDerivable_boundIn cmpBody_valid _) (termOutside_var_ge (by omega)))
        (eqSymm (andER (pair3_inj (andEL (weakHead assumeHead))))) ?_
      rw [form_subst_self]
      exact andER assumeHead

theorem cmpO_elim {Γ : List Form} {a b r : Term}
    (ha : TermBelow 800 a) (hb : TermBelow 800 b) (hr : TermBelow 800 r)
    (h : Prov Γ (CmpO a b r)) :
    Prov Γ (.or (.and (.and (.eq a zeroO) (.eq b zeroO)) (.eq r (.succ .zero)))
           (.or (.and (.eq a zeroO) (.and (.ex hv0 (.ex hv1 (.eq b (consO (.var hv0) (.var hv1))))) (.eq r .zero)))
           (.or (.and (.ex hv0 (.ex hv1 (.eq a (consO (.var hv0) (.var hv1))))) (.and (.eq b zeroO) (.eq r (.succ (.succ .zero)))))
                (.ex hv0 (.ex hv1 (.ex hv2 (.ex hv3
                  (.and (.eq a (consO (.var hv0) (.var hv1)))
                  (.and (.eq b (consO (.var hv2) (.var hv3)))
                    (.or (.and (.eq r .zero) (LtO (.var hv0) (.var hv2)))
                    (.or (.and (.eq r (.succ (.succ .zero))) (GtO (.var hv0) (.var hv2)))
                         (.and (EqO (.var hv0) (.var hv2)) (CmpO (.var hv1) (.var hv3) r))))))))))))) := by
  have hi := inst3 (Γ := Γ) cmpO_elim_closed
    (allBoundIn_imp (hornDerivable_boundIn cmpBody_valid _)
      (allBoundIn_or (allBoundIn_and (allBoundIn_and (allBoundIn_eq _ _ _ _) (allBoundIn_eq _ _ _ _)) (allBoundIn_eq _ _ _ _))
      (allBoundIn_or (allBoundIn_and (allBoundIn_eq _ _ _ _) (allBoundIn_and (allBoundIn_ex (by omega) (by omega) (allBoundIn_ex (by omega) (by omega) (allBoundIn_eq _ _ _ _))) (allBoundIn_eq _ _ _ _)))
      (allBoundIn_or (allBoundIn_and (allBoundIn_ex (by omega) (by omega) (allBoundIn_ex (by omega) (by omega) (allBoundIn_eq _ _ _ _))) (allBoundIn_and (allBoundIn_eq _ _ _ _) (allBoundIn_eq _ _ _ _)))
        (allBoundIn_ex (by omega) (by omega) (allBoundIn_ex (by omega) (by omega) (allBoundIn_ex (by omega) (by omega) (allBoundIn_ex (by omega) (by omega)
          (allBoundIn_and (allBoundIn_eq _ _ _ _) (allBoundIn_and (allBoundIn_eq _ _ _ _)
            (allBoundIn_or (allBoundIn_and (allBoundIn_eq _ _ _ _) (hornDerivable_boundIn cmpBody_valid _))
            (allBoundIn_or (allBoundIn_and (allBoundIn_eq _ _ _ _) (hornDerivable_boundIn cmpBody_valid _))
              (allBoundIn_and (hornDerivable_boundIn cmpBody_valid _) (hornDerivable_boundIn cmpBody_valid _))))))))))))))
    ha hb hr
  simp only [Form.subst, form_subst_or, form_subst_and,
    form_subst_ex_ne (show hv0 ≠ 906 by omega), form_subst_ex_ne (show hv1 ≠ 906 by omega),
    form_subst_ex_ne (show hv2 ≠ 906 by omega), form_subst_ex_ne (show hv3 ≠ 906 by omega),
    form_subst_ex_ne (show hv0 ≠ 907 by omega), form_subst_ex_ne (show hv1 ≠ 907 by omega),
    form_subst_ex_ne (show hv2 ≠ 907 by omega), form_subst_ex_ne (show hv3 ≠ 907 by omega),
    form_subst_ex_ne (show hv0 ≠ 908 by omega), form_subst_ex_ne (show hv1 ≠ 908 by omega),
    form_subst_ex_ne (show hv2 ≠ 908 by omega), form_subst_ex_ne (show hv3 ≠ 908 by omega),
    consO_subst, Term.subst, ↓reduceIte,
    show (907 : Nat) ≠ 906 by omega, show (908 : Nat) ≠ 906 by omega, show (908 : Nat) ≠ 907 by omega,
    show hv0 ≠ 906 by omega, show hv1 ≠ 906 by omega, show hv2 ≠ 906 by omega, show hv3 ≠ 906 by omega,
    show hv0 ≠ 907 by omega, show hv1 ≠ 907 by omega, show hv2 ≠ 907 by omega, show hv3 ≠ 907 by omega,
    show hv0 ≠ 908 by omega, show hv1 ≠ 908 by omega, show hv2 ≠ 908 by omega, show hv3 ≠ 908 by omega,
    cmpO_subst (x := 906) (Or.inr (by omega)),
    cmpO_subst (x := 907) (Or.inr (by omega)),
    cmpO_subst (x := 908) (Or.inr (by omega)),
    term_subst_of_not_free a 907 _ (termBelow_not_mem ha (by omega)),
    term_subst_of_not_free a 908 _ (termBelow_not_mem ha (by omega)),
    term_subst_of_not_free b 908 _ (termBelow_not_mem hb (by omega))] at hi
  exact impE hi h

/-! ## 5b. Below-800 Helpers: `AllFreeBelow`, `inst0..inst0123`, `exE_as`, `PAt` -/

/-- Context-propagating `have` helper: unifies `Γ` from the goal before elaborating `hp`. -/
theorem useH {Γ : List Form} {p q : Form} (h : Prov Γ p → Prov Γ q) (hp : Prov Γ p) : Prov Γ q := h hp

macro "haveP " x:ident " := " t:term : tactic =>
  `(tactic| refine useH (fun $x => ?_) ($t))
macro "haveP " x:ident " : " ty:term " := " t:term : tactic =>
  `(tactic| refine useH (p := $ty) (fun $x => ?_) ($t))

theorem zero_ne_one {Γ : List Form} : Prov Γ (.neg (.eq .zero (.succ .zero))) :=
  negI (negE (succNeZero .zero) (eqSymm assumeHead))
theorem zero_ne_two {Γ : List Form} : Prov Γ (.neg (.eq .zero (.succ (.succ .zero)))) :=
  negI (negE (succNeZero (.succ .zero)) (eqSymm assumeHead))
theorem one_ne_two {Γ : List Form} : Prov Γ (.neg (.eq (.succ .zero) (.succ (.succ .zero)))) :=
  negI (negE (succNeZero .zero) (eqSymm (succInj assumeHead)))

def AllFreeBelow (N : Nat) (f : Form) : Prop := ∀ x ∈ f.freeVars, x < N

theorem allFreeBelow_not_mem {N x : Nat} {f : Form} (hf : AllFreeBelow N f) (hx : N ≤ x) :
    x ∉ f.freeVars := fun hm => Nat.not_lt_of_ge hx (hf x hm)
theorem allFreeBelow_mono {M N : Nat} {f : Form} (h : M ≤ N) (hf : AllFreeBelow M f) :
    AllFreeBelow N f := fun x hx => Nat.lt_of_lt_of_le (hf x hx) h
theorem allFreeBelow_eq {N : Nat} {a b : Term} (ha : TermBelow N a) (hb : TermBelow N b) :
    AllFreeBelow N (.eq a b) := fun x hx => by
  simp only [Form.freeVars, List.mem_append] at hx; rcases hx with h | h; exact ha x h; exact hb x h
theorem allFreeBelow_lt {N : Nat} {a b : Term} (ha : TermBelow N a) (hb : TermBelow N b) :
    AllFreeBelow N (.lt a b) := fun x hx => by
  simp only [Form.freeVars, List.mem_append] at hx; rcases hx with h | h; exact ha x h; exact hb x h
theorem allFreeBelow_neg {N : Nat} {a : Form} (ha : AllFreeBelow N a) : AllFreeBelow N (.neg a) := ha
theorem allFreeBelow_imp {N : Nat} {a b : Form} (ha : AllFreeBelow N a) (hb : AllFreeBelow N b) :
    AllFreeBelow N (.imp a b) := fun x hx => by
  simp only [Form.freeVars, List.mem_append] at hx; rcases hx with h | h; exact ha x h; exact hb x h
theorem allFreeBelow_and {N : Nat} {a b : Form} (ha : AllFreeBelow N a) (hb : AllFreeBelow N b) :
    AllFreeBelow N (.and a b) := allFreeBelow_neg (allFreeBelow_imp ha (allFreeBelow_neg hb))
theorem allFreeBelow_or {N : Nat} {a b : Form} (ha : AllFreeBelow N a) (hb : AllFreeBelow N b) :
    AllFreeBelow N (.or a b) := allFreeBelow_imp (allFreeBelow_neg ha) hb
theorem allFreeBelow_all {N x : Nat} {a : Form} (ha : ∀ z ∈ a.freeVars, z = x ∨ z < N) :
    AllFreeBelow N (.all x a) := fun z hz => by
  simp only [Form.freeVars, List.mem_filter, bne_iff_ne, ne_eq] at hz
  rcases ha z hz.1 with rfl | h; exact absurd rfl hz.2; exact h
theorem allFreeBelow_ex {N x : Nat} {a : Form} (ha : ∀ z ∈ a.freeVars, z = x ∨ z < N) :
    AllFreeBelow N (.ex x a) := allFreeBelow_neg (allFreeBelow_all ha)
theorem allFreeBelow_horn {N : Nat} {body : HornBody} (hv : body.Valid []) {t : Term}
    (ht : TermBelow N t) : AllFreeBelow N (hornDerivable body t) := fun x hx =>
  ht x (hornDerivable_freeVars hv t x hx)

theorem freshInCtx_of_below {N x : Nat} {Γ : List Form}
    (hΓ : ∀ f ∈ Γ, AllFreeBelow N f) (hx : N ≤ x) : FreshInCtx x Γ :=
  fun f hf => allFreeBelow_not_mem (hΓ f hf) hx

/-- Instantiate closed `∀ 0, F` at `TermBelow 800 t1`. -/
theorem inst0 {Γ : List Form} {F : Form} (h : Derives (.all 0 F))
    (hB : AllBoundIn 800 906 F) {t1 : Term} (ht1 : TermBelow 800 t1) :
    Prov Γ (F.subst 0 t1) :=
  allE 0 t1 F (safe_of_boundIn_below hB ht1) (ofDerives (Γ := Γ) h)

/-- Lift closed `∀ 0, ∀ 1, F` to `∀ 906, ∀ 907, ...` and instantiate at `TermBelow 800 t1 t2`. -/
theorem inst01 {Γ : List Form} {F : Form} (h : Derives (.all 0 (.all 1 F)))
    (hB : AllBoundIn 800 906 F) {t1 t2 : Term}
    (ht1 : TermBelow 800 t1) (ht2 : TermBelow 800 t2) :
    Prov Γ ((((F.subst 0 (.var 906)).subst 1 (.var 907)).subst 906 t1).subst 907 t2) := by
  have h1 := allE 0 (.var 906) (.all 1 F) (safe_of_not_bound fun y hy hm => by
    simp only [Term.vars, List.mem_singleton] at hm; subst hm
    simp only [boundVars, List.mem_cons] at hy
    rcases hy with h0 | h'; omega; have := hB 906 h'; omega) (ofDerives (Γ := []) h)
  rw [form_subst_all_ne (by omega)] at h1
  have h2 := allE 1 (.var 907) (F.subst 0 (.var 906)) (safe_of_boundIn_outside
    (fun y hy => by rw [boundVars_subst] at hy; exact hB y hy) (termOutside_var_ge (by omega))) h1
  have hCl : Derives (.all 906 (.all 907 ((F.subst 0 (.var 906)).subst 1 (.var 907)))) :=
    allI 906 (freshInCtx_nil _) (allI 907 (freshInCtx_nil _) h2)
  exact inst2 (Γ := Γ) hCl (fun y hy => by rw [boundVars_subst, boundVars_subst] at hy; exact hB y hy) ht1 ht2

/-- Instantiate closed `∀ 0, ∀ 1, ∀ 2, F` at `TermBelow 800 t1 t2 t3`. -/
theorem inst012 {Γ : List Form} {F : Form} (h : Derives (.all 0 (.all 1 (.all 2 F))))
    (hB : AllBoundIn 800 906 F) {t1 t2 t3 : Term}
    (ht1 : TermBelow 800 t1) (ht2 : TermBelow 800 t2) (ht3 : TermBelow 800 t3) :
    Prov Γ ((((((F.subst 0 (.var 906)).subst 1 (.var 907)).subst 2 (.var 908)).subst 906 t1).subst 907 t2).subst 908 t3) := by
  have h1 := allE 0 (.var 906) (.all 1 (.all 2 F)) (safe_of_not_bound fun y hy hm => by
    simp only [Term.vars, List.mem_singleton] at hm; subst hm
    simp only [boundVars, List.mem_cons] at hy
    rcases hy with h0 | h1 | h'; omega; omega; have := hB 906 h'; omega) (ofDerives (Γ := []) h)
  rw [form_subst_all_ne (by omega), form_subst_all_ne (by omega)] at h1
  have h2 := allE 1 (.var 907) (.all 2 (F.subst 0 (.var 906))) (safe_of_not_bound fun y hy hm => by
    simp only [Term.vars, List.mem_singleton] at hm; subst hm
    simp only [boundVars, List.mem_cons] at hy
    rcases hy with h0 | h'; omega; rw [boundVars_subst] at h'; have := hB 907 h'; omega) h1
  rw [form_subst_all_ne (by omega)] at h2
  have h3 := allE 2 (.var 908) ((F.subst 0 (.var 906)).subst 1 (.var 907)) (safe_of_boundIn_outside
    (fun y hy => by rw [boundVars_subst, boundVars_subst] at hy; exact hB y hy) (termOutside_var_ge (by omega))) h2
  have hCl : Derives (.all 906 (.all 907 (.all 908 (((F.subst 0 (.var 906)).subst 1 (.var 907)).subst 2 (.var 908))))) :=
    allI 906 (freshInCtx_nil _) (allI 907 (freshInCtx_nil _) (allI 908 (freshInCtx_nil _) h3))
  exact inst3 (Γ := Γ) hCl (fun y hy => by rw [boundVars_subst, boundVars_subst, boundVars_subst] at hy; exact hB y hy) ht1 ht2 ht3

/-- Instantiate closed `∀ 0, ∀ 1, ∀ 2, ∀ 3, F` at `TermBelow 800 t1 t2 t3 t4`. -/
theorem inst0123 {Γ : List Form} {F : Form} (h : Derives (.all 0 (.all 1 (.all 2 (.all 3 F)))))
    (hB : AllBoundIn 800 906 F) {t1 t2 t3 t4 : Term}
    (ht1 : TermBelow 800 t1) (ht2 : TermBelow 800 t2) (ht3 : TermBelow 800 t3) (ht4 : TermBelow 800 t4) :
    Prov Γ ((((((((F.subst 0 (.var 906)).subst 1 (.var 907)).subst 2 (.var 908)).subst 3 (.var 909)).subst 906 t1).subst 907 t2).subst 908 t3).subst 909 t4) := by
  have h1 := allE 0 (.var 906) (.all 1 (.all 2 (.all 3 F))) (safe_of_not_bound fun y hy hm => by
    simp only [Term.vars, List.mem_singleton] at hm; subst hm
    simp only [boundVars, List.mem_cons] at hy
    rcases hy with h0 | h1 | h2 | h'; omega; omega; omega; have := hB 906 h'; omega) (ofDerives (Γ := []) h)
  rw [form_subst_all_ne (by omega), form_subst_all_ne (by omega), form_subst_all_ne (by omega)] at h1
  have h2 := allE 1 (.var 907) (.all 2 (.all 3 (F.subst 0 (.var 906)))) (safe_of_not_bound fun y hy hm => by
    simp only [Term.vars, List.mem_singleton] at hm; subst hm
    simp only [boundVars, List.mem_cons] at hy
    rcases hy with h0 | h1 | h'; omega; omega; rw [boundVars_subst] at h'; have := hB 907 h'; omega) h1
  rw [form_subst_all_ne (by omega), form_subst_all_ne (by omega)] at h2
  have h3 := allE 2 (.var 908) (.all 3 ((F.subst 0 (.var 906)).subst 1 (.var 907))) (safe_of_not_bound fun y hy hm => by
    simp only [Term.vars, List.mem_singleton] at hm; subst hm
    simp only [boundVars, List.mem_cons] at hy
    rcases hy with h0 | h'; omega; rw [boundVars_subst, boundVars_subst] at h'; have := hB 908 h'; omega) h2
  rw [form_subst_all_ne (by omega)] at h3
  have h4 := allE 3 (.var 909) (((F.subst 0 (.var 906)).subst 1 (.var 907)).subst 2 (.var 908))
    (safe_of_boundIn_outside (fun y hy => by rw [boundVars_subst, boundVars_subst, boundVars_subst] at hy; exact hB y hy)
      (termOutside_var_ge (by omega))) h3
  have hCl : Derives (.all 906 (.all 907 (.all 908 (.all 909 ((((F.subst 0 (.var 906)).subst 1 (.var 907)).subst 2 (.var 908)).subst 3 (.var 909)))))) :=
    allI 906 (freshInCtx_nil _) (allI 907 (freshInCtx_nil _) (allI 908 (freshInCtx_nil _) (allI 909 (freshInCtx_nil _) h4)))
  exact inst4 (Γ := Γ) hCl (fun y hy => by rw [boundVars_subst, boundVars_subst, boundVars_subst, boundVars_subst] at hy; exact hB y hy) ht1 ht2 ht3 ht4

theorem term_vars_subst_sub (t : Term) (x : Nat) (s : Term) {z : Nat}
    (hz : z ∈ (t.subst x s).vars) : (z ∈ t.vars ∧ z ≠ x) ∨ z ∈ s.vars := by
  induction t with
  | zero => simp [Term.subst, Term.vars] at hz
  | var y =>
    simp only [Term.subst] at hz
    split at hz
    · exact Or.inr hz
    · simp only [Term.vars, List.mem_singleton] at hz; subst hz; exact Or.inl ⟨by simp [Term.vars], by assumption⟩
  | succ a ih => exact ih hz
  | add a b iha ihb | mul a b iha ihb =>
    simp only [Term.subst, Term.vars, List.mem_append] at hz
    rcases hz with h | h
    · rcases iha h with ⟨hm, hne⟩ | hs; exact Or.inl ⟨List.mem_append_left _ hm, hne⟩; exact Or.inr hs
    · rcases ihb h with ⟨hm, hne⟩ | hs; exact Or.inl ⟨List.mem_append_right _ hm, hne⟩; exact Or.inr hs

theorem form_freeVars_subst_sub (p : Form) (x : Nat) (s : Term) {z : Nat}
    (hz : z ∈ (p.subst x s).freeVars) : (z ∈ p.freeVars ∧ z ≠ x) ∨ z ∈ s.vars := by
  induction p with
  | eq a b | lt a b =>
    simp only [Form.subst, Form.freeVars, List.mem_append] at hz
    rcases hz with h | h
    · rcases term_vars_subst_sub a x s h with ⟨hm, hne⟩ | hs
      · exact Or.inl ⟨List.mem_append_left _ hm, hne⟩
      · exact Or.inr hs
    · rcases term_vars_subst_sub b x s h with ⟨hm, hne⟩ | hs
      · exact Or.inl ⟨List.mem_append_right _ hm, hne⟩
      · exact Or.inr hs
  | imp a b iha ihb =>
    simp only [Form.subst, Form.freeVars, List.mem_append] at hz
    rcases hz with h | h
    · rcases iha h with ⟨hm, hne⟩ | hs; exact Or.inl ⟨List.mem_append_left _ hm, hne⟩; exact Or.inr hs
    · rcases ihb h with ⟨hm, hne⟩ | hs; exact Or.inl ⟨List.mem_append_right _ hm, hne⟩; exact Or.inr hs
  | neg a ih => exact ih hz
  | all y a ih =>
    simp only [Form.subst] at hz
    split at hz
    · subst ‹y = x›
      simp only [Form.freeVars, List.mem_filter, bne_iff_ne, ne_eq] at hz
      exact Or.inl ⟨by simp [Form.freeVars, hz.1, hz.2], hz.2⟩
    · simp only [Form.freeVars, List.mem_filter, bne_iff_ne, ne_eq] at hz
      rcases ih hz.1 with ⟨hm, hne⟩ | hs
      · exact Or.inl ⟨by simp [Form.freeVars, hm, hz.2], hne⟩
      · exact Or.inr hs

/-- Unpack `∃ y, p` directly into a fresh variable `v < 800`, with zero capture checks on `y`. -/
theorem exE_as {Γ : List Form} (y v : Nat) {p q : Form}
    (hex : Prov Γ (.ex y p))
    (hBp : AllBoundIn 800 906 p) (hv800 : v < 800)
    (hyΓ : FreshInCtx y Γ) (hyq : y ∉ q.freeVars)
    (hvΓ : FreshInCtx v Γ) (hvq : v ∉ q.freeVars) (hvp : v ∉ p.freeVars)
    (hbody : Prov (p.subst y (.var v) :: Γ) q) : Prov Γ q := by
  refine exE y hyΓ hyq hex ?_
  have hExV : Prov (p :: Γ) (.ex v (.eq (.var v) (.var y))) :=
    exI v (.var y) (.eq (.var v) (.var y)) trivial (by simp [Form.subst, Term.subst]; exact eqRefl _)
  refine exE v (freshInCtx_cons hvp hvΓ) hvq hExV ?_
  have hSub : Prov (.eq (.var v) (.var y) :: p :: Γ) (p.subst y (.var v)) :=
    eqSubstCtx y (.var y) (.var v) p
      (safe_self y p) (safe_of_boundIn_below hBp (termBelow_var hv800))
      (eqSymm assumeHead) (by rw [form_subst_self]; exact weakHead assumeHead)
  exact cut hSub (weakSub (fun f hf => by
    rcases List.mem_cons.mp hf with rfl | hm
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hm))) hbody)

/-- Unpack `∃ y1 y2, p` directly into fresh `v1 v2 < 800` (with `y1, y2 ∈ [800, 906)` distinct). -/
theorem exE2_as {Γ : List Form} (y1 y2 v1 v2 : Nat) {p q : Form}
    (hex : Prov Γ (.ex y1 (.ex y2 p)))
    (hy2 : 800 ≤ y2 ∧ y2 < 906) (hyne : y1 ≠ y2)
    (hBp : AllBoundIn 800 906 p) (hv1Lt : v1 < 800) (hv2Lt : v2 < 800) (hvne : v1 ≠ v2)
    (hy1Γ : FreshInCtx y1 Γ) (hy2Γ : FreshInCtx y2 Γ)
    (hy1q : y1 ∉ q.freeVars) (hy2q : y2 ∉ q.freeVars)
    (hv1Γ : FreshInCtx v1 Γ) (hv2Γ : FreshInCtx v2 Γ)
    (hv1q : v1 ∉ q.freeVars) (hv2q : v2 ∉ q.freeVars)
    (hv1p : v1 ∉ p.freeVars) (hv2p : v2 ∉ p.freeVars)
    (hbody : Prov ((p.subst y1 (.var v1)).subst y2 (.var v2) :: Γ) q) : Prov Γ q := by
  refine exE_as y1 v1 hex (allBoundIn_ex hy2.1 hy2.2 hBp) hv1Lt hy1Γ hy1q hv1Γ hv1q
    (not_mem_freeVars_ex (Or.inr hv1p)) ?_
  rw [form_subst_ex_ne (Ne.symm hyne)]
  refine exE_as y2 v2 assumeHead (fun z hz => by rw [boundVars_subst] at hz; exact hBp z hz) hv2Lt
    (freshInCtx_cons (not_mem_freeVars_ex_self y2 _) hy2Γ) hy2q
    (freshInCtx_cons (not_mem_freeVars_ex (Or.inr fun hm => by
      rcases form_freeVars_subst_sub p y1 (.var v1) hm with h1 | h2
      · exact hv2p h1.1
      · simp [Term.vars] at h2; exact hvne h2.symm)) hv2Γ)
    hv2q
    (fun hm => by
      rcases form_freeVars_subst_sub p y1 (.var v1) hm with h1 | h2
      · exact hv2p h1.1
      · simp [Term.vars] at h2; exact hvne h2.symm)
    (weakSub (fun f hf => by
      rcases List.mem_cons.mp hf with rfl | hm
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hm)) hbody)

/-- Unpack `∃ y1 y2 y3, p` into fresh `v1 v2 v3 < 800`. -/
theorem exE3_as {Γ : List Form} (y1 y2 y3 v1 v2 v3 : Nat) {p q : Form}
    (hex : Prov Γ (.ex y1 (.ex y2 (.ex y3 p))))
    (hy2 : 800 ≤ y2 ∧ y2 < 906) (hy3 : 800 ≤ y3 ∧ y3 < 906)
    (hylt : y1 < y2 ∧ y2 < y3)
    (hBp : AllBoundIn 800 906 p)
    (hvlt : v1 < v2 ∧ v2 < v3 ∧ v3 < 800)
    (hyΓ : FreshInCtx y1 Γ ∧ FreshInCtx y2 Γ ∧ FreshInCtx y3 Γ)
    (hyq : y1 ∉ q.freeVars ∧ y2 ∉ q.freeVars ∧ y3 ∉ q.freeVars)
    (hvΓ : FreshInCtx v1 Γ ∧ FreshInCtx v2 Γ ∧ FreshInCtx v3 Γ)
    (hvq : v1 ∉ q.freeVars ∧ v2 ∉ q.freeVars ∧ v3 ∉ q.freeVars)
    (hvp : v1 ∉ p.freeVars ∧ v2 ∉ p.freeVars ∧ v3 ∉ p.freeVars)
    (hbody : Prov (((p.subst y1 (.var v1)).subst y2 (.var v2)).subst y3 (.var v3) :: Γ) q) :
    Prov Γ q := by
  refine exE2_as y1 y2 v1 v2 hex hy2 (by omega) (allBoundIn_ex hy3.1 hy3.2 hBp) (by omega) (by omega) (by omega)
    hyΓ.1 hyΓ.2.1 hyq.1 hyq.2.1 hvΓ.1 hvΓ.2.1 hvq.1 hvq.2.1
    (not_mem_freeVars_ex (Or.inr hvp.1)) (not_mem_freeVars_ex (Or.inr hvp.2.1)) ?_
  rw [form_subst_ex_ne (by omega), form_subst_ex_ne (by omega)]
  have hvp3 : v3 ∉ ((p.subst y1 (.var v1)).subst y2 (.var v2)).freeVars := fun hm => by
    rcases form_freeVars_subst_sub _ y2 (.var v2) hm with h1 | h2
    · rcases form_freeVars_subst_sub p y1 (.var v1) h1.1 with ha | hb
      · exact hvp.2.2 ha.1
      · simp [Term.vars] at hb; omega
    · simp [Term.vars] at h2; omega
  refine exE_as y3 v3 assumeHead (fun z hz => by rw [boundVars_subst, boundVars_subst] at hz; exact hBp z hz)
    (by omega) (freshInCtx_cons (not_mem_freeVars_ex_self y3 _) hyΓ.2.2) hyq.2.2
    (freshInCtx_cons (not_mem_freeVars_ex (Or.inr hvp3)) hvΓ.2.2) hvq.2.2 hvp3
    (weakSub (fun f hf => by
      rcases List.mem_cons.mp hf with rfl | hm
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hm)) hbody)

/-- Unpack `∃ y1 y2 y3 y4, p` into fresh `v1 v2 v3 v4 < 800`. -/
theorem exE4_as {Γ : List Form} (y1 y2 y3 y4 v1 v2 v3 v4 : Nat) {p q : Form}
    (hex : Prov Γ (.ex y1 (.ex y2 (.ex y3 (.ex y4 p)))))
    (hy2 : 800 ≤ y2 ∧ y2 < 906) (hy3 : 800 ≤ y3 ∧ y3 < 906) (hy4 : 800 ≤ y4 ∧ y4 < 906)
    (hylt : y1 < y2 ∧ y2 < y3 ∧ y3 < y4)
    (hBp : AllBoundIn 800 906 p)
    (hvlt : v1 < v2 ∧ v2 < v3 ∧ v3 < v4 ∧ v4 < 800)
    (hyΓ : FreshInCtx y1 Γ ∧ FreshInCtx y2 Γ ∧ FreshInCtx y3 Γ ∧ FreshInCtx y4 Γ)
    (hyq : y1 ∉ q.freeVars ∧ y2 ∉ q.freeVars ∧ y3 ∉ q.freeVars ∧ y4 ∉ q.freeVars)
    (hvΓ : FreshInCtx v1 Γ ∧ FreshInCtx v2 Γ ∧ FreshInCtx v3 Γ ∧ FreshInCtx v4 Γ)
    (hvq : v1 ∉ q.freeVars ∧ v2 ∉ q.freeVars ∧ v3 ∉ q.freeVars ∧ v4 ∉ q.freeVars)
    (hvp : v1 ∉ p.freeVars ∧ v2 ∉ p.freeVars ∧ v3 ∉ p.freeVars ∧ v4 ∉ p.freeVars)
    (hbody : Prov ((((p.subst y1 (.var v1)).subst y2 (.var v2)).subst y3 (.var v3)).subst y4 (.var v4) :: Γ) q) :
    Prov Γ q := by
  refine exE2_as y1 y2 v1 v2 hex hy2 (by omega)
    (allBoundIn_ex hy3.1 hy3.2 (allBoundIn_ex hy4.1 hy4.2 hBp)) (by omega) (by omega) (by omega)
    hyΓ.1 hyΓ.2.1 hyq.1 hyq.2.1 hvΓ.1 hvΓ.2.1 hvq.1 hvq.2.1
    (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr hvp.1))))
    (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr hvp.2.1)))) ?_
  rw [form_subst_ex_ne (by omega), form_subst_ex_ne (by omega),
      form_subst_ex_ne (by omega), form_subst_ex_ne (by omega)]
  have hvp3 : v3 ∉ ((p.subst y1 (.var v1)).subst y2 (.var v2)).freeVars := fun hm => by
    rcases form_freeVars_subst_sub _ y2 (.var v2) hm with h1 | h2
    · rcases form_freeVars_subst_sub p y1 (.var v1) h1.1 with ha | hb
      · exact hvp.2.2.1 ha.1
      · simp [Term.vars] at hb; omega
    · simp [Term.vars] at h2; omega
  have hvp4 : v4 ∉ ((p.subst y1 (.var v1)).subst y2 (.var v2)).freeVars := fun hm => by
    rcases form_freeVars_subst_sub _ y2 (.var v2) hm with h1 | h2
    · rcases form_freeVars_subst_sub p y1 (.var v1) h1.1 with ha | hb
      · exact hvp.2.2.2 ha.1
      · simp [Term.vars] at hb; omega
    · simp [Term.vars] at h2; omega
  refine exE2_as y3 y4 v3 v4 assumeHead hy4 (by omega)
    (fun z hz => by rw [boundVars_subst, boundVars_subst] at hz; exact hBp z hz)
    (by omega) (by omega) (by omega)
    (freshInCtx_cons (not_mem_freeVars_ex_self y3 _) hyΓ.2.2.1)
    (freshInCtx_cons (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex_self y4 _))) hyΓ.2.2.2)
    hyq.2.2.1 hyq.2.2.2
    (freshInCtx_cons (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr hvp3)))) hvΓ.2.2.1)
    (freshInCtx_cons (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr hvp4)))) hvΓ.2.2.2)
    hvq.2.2.1 hvq.2.2.2 hvp3 hvp4
    (weakSub (fun f hf => by
      rcases List.mem_cons.mp hf with rfl | hm
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hm)) hbody)

/-- Bound-variable discipline for inductive statements: inner quantifiers live in `[700, 780)`,
    Horn/Hardy quantifiers live in `[800, 906)`, leaving `[0, 700)`, `[780, 800)`, and `≥ 906` capture-free. -/
def ValidIndBound (F : Form) : Prop :=
  ∀ y ∈ boundVars F, (700 ≤ y ∧ y < 780) ∨ (800 ≤ y ∧ y < 906)

theorem validIndBound_of_boundIn {F : Form} (h : AllBoundIn 800 906 F) : ValidIndBound F :=
  fun y hy => Or.inr (h y hy)
theorem validIndBound_eq (a b : Term) : ValidIndBound (.eq a b) := fun _ h => nomatch h
theorem validIndBound_lt (a b : Term) : ValidIndBound (.lt a b) := fun _ h => nomatch h
theorem validIndBound_neg {a : Form} (h : ValidIndBound a) : ValidIndBound (.neg a) := h
theorem validIndBound_imp {a b : Form} (ha : ValidIndBound a) (hb : ValidIndBound b) :
    ValidIndBound (.imp a b) := fun y hy => by
  simp only [boundVars, List.mem_append] at hy; rcases hy with h | h; exact ha y h; exact hb y h
theorem validIndBound_and {a b : Form} (ha : ValidIndBound a) (hb : ValidIndBound b) :
    ValidIndBound (.and a b) := validIndBound_neg (validIndBound_imp ha (validIndBound_neg hb))
theorem validIndBound_or {a b : Form} (ha : ValidIndBound a) (hb : ValidIndBound b) :
    ValidIndBound (.or a b) := validIndBound_imp (validIndBound_neg ha) hb
theorem validIndBound_all {x : Nat} {a : Form} (hx : 700 ≤ x ∧ x < 780) (ha : ValidIndBound a) :
    ValidIndBound (.all x a) := fun y hy => by
  simp only [boundVars, List.mem_cons] at hy; rcases hy with rfl | h; exact Or.inl hx; exact ha y h
theorem validIndBound_ex {x : Nat} {a : Form} (hx : 700 ≤ x ∧ x < 780) (ha : ValidIndBound a) :
    ValidIndBound (.ex x a) := validIndBound_neg (validIndBound_all hx (validIndBound_neg ha))
theorem validIndBound_safe_below {x : Nat} {t : Term} {F : Form}
    (hB : ValidIndBound F) (ht : TermBelow 700 t) : SafeSubst x t F :=
  safe_of_not_bound fun y hy hm => by
    have := ht y hm; rcases hB y hy with ⟨h1, _⟩ | ⟨h1, _⟩ <;> omega
theorem validIndBound_safe_mid {x v : Nat} {F : Form}
    (hB : ValidIndBound F) (hv : 780 ≤ v ∧ v < 800) : SafeSubst x (.var v) F :=
  safe_of_not_bound fun y hy hm => by
    simp only [Term.vars, List.mem_singleton] at hm; subst hm
    rcases hB y hy with ⟨_, _⟩ | ⟨_, _⟩ <;> omega

/-- Strong induction on variable `0` with IH variable `790`. -/
theorem strongInd1 {F : Form} (hB : ValidIndBound F)
    (hStep : Prov [.all 790 (.imp (.lt (.var 790) (.var 0)) (F.subst 0 (.var 790)))] F) :
    Derives (.all 0 F) :=
  strongIndOn (Γ := []) 0 790 F (by omega) (freshInCtx_nil _) (freshInCtx_nil _)
    (validIndBound_safe_mid hB ⟨by omega, by omega⟩) hStep

/-- Apply IH of `strongInd1` at any `TermBelow 700 a` with `a < .var 0`. -/
theorem useIH1 {Γ : List Form} {F : Form} (hB : ValidIndBound F) (hF : AllFreeBelow 700 F)
    (hIH : Prov Γ (.all 790 (.imp (.lt (.var 790) (.var 0)) (F.subst 0 (.var 790)))))
    {a : Term} (ha : TermBelow 700 a) (hlt : Prov Γ (.lt a (.var 0))) :
    Prov Γ (F.subst 0 a) := by
  have h1 := allE 790 a (.imp (.lt (.var 790) (.var 0)) (F.subst 0 (.var 790)))
    (validIndBound_safe_below (validIndBound_imp (validIndBound_lt _ _)
      (fun y hy => by rw [boundVars_subst] at hy; exact hB y hy)) ha) hIH
  have h790NF : 790 ∉ F.freeVars := allFreeBelow_not_mem (N := 700) hF (by omega)
  have h790NB : 790 ∉ boundVars F := fun hm => by rcases hB 790 hm with ⟨_, _⟩ | ⟨_, _⟩ <;> omega
  simp only [Form.subst, Term.subst, show (0 : Nat) ≠ 790 by omega, ↓reduceIte,
    form_subst_comp_not_mem F 0 790 a h790NF h790NB] at h1
  exact impE h1 hlt

/-- Strong induction on `(.var 0) + (.var 1)` with IH vars `790, 791`. -/
theorem strongIndSum2 {F : Form} (hB : ValidIndBound F) (hF : AllFreeBelow 2 F)
    (hStep : Prov [.all 790 (.all 791 (.imp (.lt (.add (.var 790) (.var 791)) (.add (.var 0) (.var 1)))
      ((F.subst 0 (.var 790)).subst 1 (.var 791))))] F) :
    Derives (.all 0 (.all 1 F)) := by
  let Q : Form := .all 0 (.all 1 (.imp (.eq (.add (.var 0) (.var 1)) (.var 795)) F))
  have hB_nb : ∀ z, (z < 700 ∨ (780 ≤ z ∧ z < 800)) → z ∉ boundVars F := fun z hz hm => by
    rcases hB z hm with ⟨_, _⟩ | ⟨_, _⟩ <;> omega
  have hQ_all : Derives (.all 795 Q) := by
    refine strongIndOn (Γ := []) 795 796 Q (by omega) (freshInCtx_nil _) (freshInCtx_nil _)
      (safe_of_not_bound fun y hy hm => by
        simp only [Term.vars, List.mem_singleton] at hm; subst hm
        simp only [Q, boundVars, List.mem_cons, List.mem_append] at hy
        rcases hy with h0 | h1 | h2 | h3; omega; omega; exact nomatch h2; exact hB_nb 796 (Or.inr ⟨by omega, by omega⟩) h3) ?_
    refine allI 0 (freshInCtx_cons (by
      intro hm; simp only [Form.bAll, Form.freeVars, List.mem_filter, List.mem_append, Term.vars,
        List.mem_singleton, bne_iff_ne, ne_eq] at hm
      rcases hm with ⟨h1 | h2, _⟩
      · rcases h1 with h | h <;> omega
      · rcases form_freeVars_subst_sub Q 795 (.var 796) h2 with ⟨hQ, _⟩ | hs
        · simp only [Q, Form.freeVars, List.mem_filter, bne_iff_ne, ne_eq] at hQ; exact hQ.2 trivial
        · simp [Term.vars] at hs) (freshInCtx_nil _))
      (allI 1 (freshInCtx_cons (by
        intro hm; simp only [Form.bAll, Form.freeVars, List.mem_filter, List.mem_append, Term.vars,
          List.mem_singleton, bne_iff_ne, ne_eq] at hm
        rcases hm with ⟨h1 | h2, _⟩
        · rcases h1 with h | h <;> omega
        · rcases form_freeVars_subst_sub Q 795 (.var 796) h2 with ⟨hQ, _⟩ | hs
          · simp only [Q, Form.freeVars, List.mem_filter, bne_iff_ne, ne_eq] at hQ; exact hQ.1.2 trivial
          · simp [Term.vars] at hs) (freshInCtx_nil _)) (impI ?_))
    have hIH2 : Prov [.eq (.add (.var 0) (.var 1)) (.var 795),
        .bAll 796 (.var 795) (Q.subst 795 (.var 796))]
        (.all 790 (.all 791 (.imp (.lt (.add (.var 790) (.var 791)) (.add (.var 0) (.var 1)))
          ((F.subst 0 (.var 790)).subst 1 (.var 791))))) := by
      refine allI 790 (freshInCtx_cons (by simp [Form.freeVars, Term.vars])
        (freshInCtx_cons (by
          intro hm; simp only [Form.bAll, Form.freeVars, List.mem_filter, List.mem_append, Term.vars,
            List.mem_singleton, bne_iff_ne, ne_eq] at hm
          rcases hm with ⟨h1 | h2, _⟩
          · rcases h1 with h | h <;> omega
          · rcases form_freeVars_subst_sub Q 795 (.var 796) h2 with ⟨hQ, _⟩ | hs
            · simp only [Q, Form.freeVars, List.mem_filter, List.mem_append, Term.vars,
                List.mem_singleton, bne_iff_ne, ne_eq] at hQ
              rcases hQ.1.1 with h | h
              · rcases h with (h' | h') | h' <;> omega
              · have := hF 790 h; omega
            · simp [Term.vars] at hs) (freshInCtx_nil _)))
        (allI 791 (freshInCtx_cons (by simp [Form.freeVars, Term.vars])
          (freshInCtx_cons (by
            intro hm; simp only [Form.bAll, Form.freeVars, List.mem_filter, List.mem_append, Term.vars,
              List.mem_singleton, bne_iff_ne, ne_eq] at hm
            rcases hm with ⟨h1 | h2, _⟩
            · rcases h1 with h | h <;> omega
            · rcases form_freeVars_subst_sub Q 795 (.var 796) h2 with ⟨hQ, _⟩ | hs
              · simp only [Q, Form.freeVars, List.mem_filter, List.mem_append, Term.vars,
                  List.mem_singleton, bne_iff_ne, ne_eq] at hQ
                rcases hQ.1.1 with h | h
                · rcases h with (h' | h') | h' <;> omega
                · have := hF 791 h; omega
              · simp [Term.vars] at hs) (freshInCtx_nil _))) (impI ?_))
      let Δ : List Form := [.lt (.add (.var 790) (.var 791)) (.add (.var 0) (.var 1)),
        .eq (.add (.var 0) (.var 1)) (.var 795),
        .bAll 796 (.var 795) (Q.subst 795 (.var 796))]
      have hLt795 : Prov Δ (.lt (.add (.var 790) (.var 791)) (.var 795)) :=
        ltRwR (.add (.var 790) (.var 791)) (weakHead assumeHead) assumeHead
      have hQsub : Q.subst 795 (.var 796) =
          .all 0 (.all 1 (.imp (.eq (.add (.var 0) (.var 1)) (.var 796)) F)) := by
        simp only [Q, Form.subst, Term.subst,
          show (0 : Nat) ≠ 795 by omega, show (1 : Nat) ≠ 795 by omega, ↓reduceIte,
          Horn.form_subst_of_not_free F 795 (.var 796) (allFreeBelow_not_mem (N := 2) hF (by omega))]
      have hBAll : Prov Δ (.bAll 796 (.var 795) (.all 0 (.all 1 (.imp (.eq (.add (.var 0) (.var 1)) (.var 796)) F)))) := by
        rw [← hQsub]; exact weakHead (weakHead assumeHead)
      have hInstS := impE (allE 796 (.add (.var 790) (.var 791))
        (.imp (.lt (.var 796) (.var 795)) (.all 0 (.all 1 (.imp (.eq (.add (.var 0) (.var 1)) (.var 796)) F))))
        (safe_of_not_bound fun y hy hm => by
          simp only [Term.vars, List.mem_append, List.mem_singleton] at hm
          simp only [boundVars, List.mem_cons, List.mem_append] at hy
          rcases hy with h0 | h1 | h2 | h3 | h4
          · exact nomatch h0
          · rcases hm with rfl | rfl <;> omega
          · rcases hm with rfl | rfl <;> omega
          · exact nomatch h3
          · rcases hm with rfl | rfl
            · exact hB_nb 790 (Or.inr ⟨by omega, by omega⟩) h4
            · exact hB_nb 791 (Or.inr ⟨by omega, by omega⟩) h4) hBAll) hLt795
      simp only [Form.subst, Term.subst,
        show (0 : Nat) ≠ 796 by omega, show (1 : Nat) ≠ 796 by omega, ↓reduceIte,
        Horn.form_subst_of_not_free F 796 _ (allFreeBelow_not_mem (N := 2) hF (by omega))] at hInstS
      have hInst0 := allE 0 (.var 790) (.all 1 (.imp (.eq (.add (.var 0) (.var 1)) (.add (.var 790) (.var 791))) F))
        (safe_of_not_bound fun y hy hm => by
          simp only [Term.vars, List.mem_singleton] at hm; subst hm
          simp only [boundVars, List.mem_cons, List.mem_append] at hy
          rcases hy with h0 | h1 | h2; omega; exact nomatch h1; exact hB_nb 790 (Or.inr ⟨by omega, by omega⟩) h2) hInstS
      simp only [Form.subst, Term.subst,
        show (1 : Nat) ≠ 0 by omega, show (790 : Nat) ≠ 0 by omega, show (791 : Nat) ≠ 0 by omega, ↓reduceIte] at hInst0
      have hInst1 := allE 1 (.var 791) (.imp (.eq (.add (.var 790) (.var 1)) (.add (.var 790) (.var 791))) (F.subst 0 (.var 790)))
        (validIndBound_safe_mid (validIndBound_imp (validIndBound_eq _ _)
          (fun y hy => by rw [boundVars_subst] at hy; exact hB y hy)) ⟨by omega, by omega⟩) hInst0
      simp only [Form.subst, Term.subst, show (790 : Nat) ≠ 1 by omega, show (791 : Nat) ≠ 1 by omega, ↓reduceIte] at hInst1
      exact impE hInst1 (eqRefl _)
    exact cut hIH2 (weakSub (fun f hf => by
      have he := List.mem_singleton.mp hf; subst he; exact List.mem_cons_self) hStep)
  have h7910 : Derives (.all 791 (.all 790 ((F.subst 0 (.var 790)).subst 1 (.var 791)))) := by
    refine allI 791 (freshInCtx_nil _) (allI 790 (freshInCtx_nil _) ?_)
    have hQs := allE 795 (.add (.var 790) (.var 791)) Q
      (safe_of_not_bound fun y hy hm => by
        simp only [Term.vars, List.mem_append, List.mem_singleton] at hm
        simp only [Q, boundVars, List.mem_cons, List.mem_append] at hy
        rcases hy with h0 | h1 | h2 | h3
        · rcases hm with rfl | rfl <;> omega
        · rcases hm with rfl | rfl <;> omega
        · exact nomatch h2
        · rcases hm with rfl | rfl
          · exact hB_nb 790 (Or.inr ⟨by omega, by omega⟩) h3
          · exact hB_nb 791 (Or.inr ⟨by omega, by omega⟩) h3) (ofDerives (Γ := []) hQ_all)
    simp only [Q, Form.subst, Term.subst,
      show (0 : Nat) ≠ 795 by omega, show (1 : Nat) ≠ 795 by omega, ↓reduceIte,
      Horn.form_subst_of_not_free F 795 _ (allFreeBelow_not_mem (N := 2) hF (by omega))] at hQs
    have h0 := allE 0 (.var 790) (.all 1 (.imp (.eq (.add (.var 0) (.var 1)) (.add (.var 790) (.var 791))) F))
      (safe_of_not_bound fun y hy hm => by
        simp only [Term.vars, List.mem_singleton] at hm; subst hm
        simp only [boundVars, List.mem_cons, List.mem_append] at hy
        rcases hy with h0 | h1 | h2; omega; exact nomatch h1; exact hB_nb 790 (Or.inr ⟨by omega, by omega⟩) h2) hQs
    simp only [Form.subst, Term.subst,
      show (1 : Nat) ≠ 0 by omega, show (790 : Nat) ≠ 0 by omega, show (791 : Nat) ≠ 0 by omega, ↓reduceIte] at h0
    have h1 := allE 1 (.var 791) (.imp (.eq (.add (.var 790) (.var 1)) (.add (.var 790) (.var 791))) (F.subst 0 (.var 790)))
      (validIndBound_safe_mid (validIndBound_imp (validIndBound_eq _ _)
        (fun y hy => by rw [boundVars_subst] at hy; exact hB y hy)) ⟨by omega, by omega⟩) h0
    simp only [Form.subst, Term.subst, show (790 : Nat) ≠ 1 by omega, show (791 : Nat) ≠ 1 by omega, ↓reduceIte] at h1
    exact impE h1 (eqRefl _)
  refine allI 0 (freshInCtx_nil _) (allI 1 (freshInCtx_nil _) ?_)
  have hA := allE 791 (.var 1) (.all 790 ((F.subst 0 (.var 790)).subst 1 (.var 791)))
    (safe_of_not_bound fun y hy hm => by
      simp only [Term.vars, List.mem_singleton] at hm; subst hm
      simp only [boundVars, List.mem_cons] at hy
      rcases hy with h0 | h1; omega; rw [boundVars_subst, boundVars_subst] at h1; exact hB_nb 1 (Or.inl (by omega)) h1)
    (ofDerives (Γ := []) h7910)
  rw [form_subst_all_ne (by omega)] at hA
  have h790NF : 790 ∉ F.freeVars := allFreeBelow_not_mem (N := 2) hF (by omega)
  have h791NF : 791 ∉ (F.subst 0 (.var 790)).freeVars := fun hm => by
    rcases form_freeVars_subst_sub F 0 (.var 790) hm with ⟨h1, _⟩ | h2
    · have := hF 791 h1; omega
    · simp [Term.vars] at h2
  have h790NB : 790 ∉ boundVars F := hB_nb 790 (Or.inr ⟨by omega, by omega⟩)
  have h791NB : 791 ∉ boundVars (F.subst 0 (.var 790)) := fun hm => by
    rw [boundVars_subst] at hm; exact hB_nb 791 (Or.inr ⟨by omega, by omega⟩) hm
  rw [form_subst_comp_not_mem (F.subst 0 (.var 790)) 1 791 (.var 1) h791NF h791NB, form_subst_self] at hA
  have hB' := allE 790 (.var 0) (F.subst 0 (.var 790))
    (validIndBound_safe_below (fun y hy => by rw [boundVars_subst] at hy; exact hB y hy)
      (termBelow_var (by omega))) hA
  rwa [form_subst_comp_not_mem F 0 790 (.var 0) h790NF h790NB, form_subst_self] at hB'

/-- Apply IH of `strongIndSum2` at any `TermBelow 700 a b` with `a + b < 0 + 1`. -/
theorem useIH2 {Γ : List Form} {F : Form} (hB : ValidIndBound F)
    (hIH : Prov Γ (.all 790 (.all 791 (.imp (.lt (.add (.var 790) (.var 791)) (.add (.var 0) (.var 1)))
      ((F.subst 0 (.var 790)).subst 1 (.var 791))))))
    {a b : Term} (ha : TermBelow 700 a) (hb : TermBelow 700 b)
    (hlt : Prov Γ (.lt (.add a b) (.add (.var 0) (.var 1)))) :
    Prov Γ ((((F.subst 0 (.var 790)).subst 1 (.var 791)).subst 790 a).subst 791 b) := by
  have h1 := allE 790 a
    (.all 791 (.imp (.lt (.add (.var 790) (.var 791)) (.add (.var 0) (.var 1)))
      ((F.subst 0 (.var 790)).subst 1 (.var 791))))
    (safe_of_not_bound fun y hy hm => by
      simp only [boundVars, List.mem_cons, List.mem_append] at hy
      rcases hy with rfl | h0 | h1
      · have := ha 791 hm; omega
      · exact nomatch h0
      · rw [boundVars_subst, boundVars_subst] at h1
        have := ha y hm; rcases hB y h1 with ⟨_, _⟩ | ⟨_, _⟩ <;> omega) hIH
  simp only [Form.subst, Term.subst,
    show (791 : Nat) ≠ 790 by omega, show (0 : Nat) ≠ 790 by omega, show (1 : Nat) ≠ 790 by omega, ↓reduceIte] at h1
  have h2 := allE 791 b
    (.imp (.lt (.add a (.var 791)) (.add (.var 0) (.var 1)))
      (((F.subst 0 (.var 790)).subst 1 (.var 791)).subst 790 a))
    (validIndBound_safe_below (validIndBound_imp (validIndBound_lt _ _)
      (fun y hy => by rw [boundVars_subst, boundVars_subst, boundVars_subst] at hy; exact hB y hy)) hb) h1
  simp only [Form.subst, Term.subst, show (0 : Nat) ≠ 791 by omega, show (1 : Nat) ≠ 791 by omega, ↓reduceIte,
    term_subst_of_not_free a 791 b (termBelow_not_mem (N := 700) ha (by omega))] at h2
  exact impE h2 hlt

theorem allFreeBelow_IH1 {F : Form} (hF : AllFreeBelow 1 F) :
    AllFreeBelow 1 (.all 790 (.imp (.lt (.var 790) (.var 0)) (F.subst 0 (.var 790)))) :=
  allFreeBelow_all fun z hz => by
    simp only [Form.freeVars, List.mem_append, Term.vars, List.mem_singleton] at hz
    rcases hz with (rfl | rfl) | h
    · exact Or.inl rfl
    · exact Or.inr (by omega)
    · rcases form_freeVars_subst_sub F 0 (.var 790) h with ⟨h1, hne⟩ | h2
      · have := hF z h1; omega
      · simp [Term.vars] at h2; exact Or.inl h2

theorem allFreeBelow_IH2 {F : Form} (hF : AllFreeBelow 2 F) :
    AllFreeBelow 2 (.all 790 (.all 791 (.imp (.lt (.add (.var 790) (.var 791)) (.add (.var 0) (.var 1)))
      ((F.subst 0 (.var 790)).subst 1 (.var 791))))) :=
  allFreeBelow_all fun z hz => by
    simp only [Form.freeVars, List.mem_filter, List.mem_append, Term.vars,
      List.mem_singleton, bne_iff_ne, ne_eq] at hz
    rcases hz with ⟨((rfl | rfl) | (rfl | rfl)) | h, hne791⟩
    · exact Or.inl rfl
    · exact absurd rfl hne791
    · exact Or.inr (by omega)
    · exact Or.inr (by omega)
    · rcases form_freeVars_subst_sub (F.subst 0 (.var 790)) 1 (.var 791) h with ⟨h1, hne1⟩ | h2
      · rcases form_freeVars_subst_sub F 0 (.var 790) h1 with ⟨h3, hne0⟩ | h4
        · have := hF z h3; omega
        · simp [Term.vars] at h4; exact Or.inl h4
      · simp [Term.vars] at h2; exact absurd h2 hne791

/-- Introduce `PAt vUser P u` from `t = u` and `P[vUser := t]` with `TermBelow 800 t`. -/
theorem PAt_intro {Γ : List Form} {vUser : Nat} {P : Form} {t u : Term}
    (hBP : AllBoundIn 800 906 P) (ht : TermBelow 800 t) (hvU : vUser ∉ u.vars)
    (heq : Prov Γ (.eq t u)) (hP : Prov Γ (P.subst vUser t)) : Prov Γ (PAt vUser P u) := by
  refine exI vUser t (.and (.eq (.var vUser) u) P)
    (safe_of_boundIn_below (allBoundIn_and (allBoundIn_eq _ _ _ _) hBP) ht) ?_
  simp only [form_subst_and, Form.subst, Term.subst, ↓reduceIte, term_subst_of_not_free u vUser t hvU]
  exact andI heq hP

/-- Eliminate `PAt vUser P u` into a fresh `w < 800`. -/
theorem PAt_elim_as {Γ : List Form} {vUser w : Nat} {P q : Form} {u : Term}
    (h : Prov Γ (PAt vUser P u))
    (hBP : AllBoundIn 800 906 P) (hw : w < 800) (hwv : w ≠ vUser)
    (hvΓ : FreshInCtx vUser Γ) (hvq : vUser ∉ q.freeVars)
    (hwΓ : FreshInCtx w Γ) (hwq : w ∉ q.freeVars)
    (hwP : w ∉ P.freeVars) (hwu : w ∉ u.vars) (hvu : vUser ∉ u.vars)
    (hbody : Prov (.and (.eq (.var w) u) (P.subst vUser (.var w)) :: Γ) q) : Prov Γ q := by
  refine exE_as vUser w h (allBoundIn_and (allBoundIn_eq _ _ _ _) hBP) hw hvΓ hvq hwΓ hwq
    (not_mem_freeVars_and (by simp [Form.freeVars, Term.vars]; exact ⟨hwv, hwu⟩) hwP) ?_
  simp only [form_subst_and, Form.subst, Term.subst, ↓reduceIte, term_subst_of_not_free u vUser (.var w) hvu]
  exact hbody

theorem not_mem_freeVars_PAt {vUser z : Nat} {P : Form} {u : Term}
    (hz : z = vUser ∨ (z ∉ u.vars ∧ z ∉ P.freeVars)) : z ∉ (PAt vUser P u).freeVars := by
  intro hm
  simp only [PAt, Form.ex, Form.and, Form.freeVars, List.mem_filter, List.mem_append, Term.vars,
    List.mem_singleton, bne_iff_ne, ne_eq] at hm
  rcases hz with rfl | ⟨hu, hP⟩
  · exact hm.2 rfl
  · rcases hm.1 with (rfl | h1) | h2
    · exact hm.2 rfl
    · exact hu h1
    · exact hP h2

/-! ## 6b. `IsRawE0` Case Elimination & Concrete Constants -/

theorem isRawE0_cases {Γ : List Form} {a : Term} {q : Form} (v1 v2 : Nat)
    (ha : TermBelow 800 a) (hv1Lt : v1 < 800) (hv2Lt : v2 < 800) (hvne : v1 ≠ v2)
    (hΓLow : ∀ y, 800 ≤ y → FreshInCtx y Γ) (hqLow : AllFreeBelow 800 q)
    (hv1Γ : FreshInCtx v1 Γ) (hv2Γ : FreshInCtx v2 Γ)
    (hv1q : v1 ∉ q.freeVars) (hv2q : v2 ∉ q.freeVars)
    (hv1a : v1 ∉ a.vars) (hv2a : v2 ∉ a.vars)
    (h : Prov Γ (IsRawE0 a))
    (hZero : Prov (.eq a zeroO :: Γ) q)
    (hCons : Prov (.and (.eq a (consO (.var v1) (.var v2)))
                        (.and (IsRawE0 (.var v1)) (IsRawE0 (.var v2))) :: Γ) q) : Prov Γ q := by
  refine orE (isRawE0_elim ha h) hZero ?_
  refine exE2_as hv0 hv1 v1 v2 assumeHead ⟨by omega, by omega⟩ (by omega)
    (allBoundIn_and (allBoundIn_eq _ _ _ _)
      (allBoundIn_and (hornDerivable_boundIn rawE0Body_valid _) (hornDerivable_boundIn rawE0Body_valid _)))
    hv1Lt hv2Lt hvne
    (freshInCtx_cons (not_mem_freeVars_ex_self hv0 _) (hΓLow hv0 (by omega)))
    (freshInCtx_cons (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex_self hv1 _))) (hΓLow hv1 (by omega)))
    (allFreeBelow_not_mem hqLow (by omega)) (allFreeBelow_not_mem hqLow (by omega))
    (freshInCtx_cons (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr
      (not_mem_freeVars_and (by simp [Form.freeVars, consO_vars, Term.vars]; exact ⟨hv1a, by omega, by omega⟩)
        (not_mem_freeVars_and (hornDerivable_not_free rawE0Body_valid (by simp [Term.vars]; omega))
                              (hornDerivable_not_free rawE0Body_valid (by simp [Term.vars]; omega)))))))) hv1Γ)
    (freshInCtx_cons (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr
      (not_mem_freeVars_and (by simp [Form.freeVars, consO_vars, Term.vars]; exact ⟨hv2a, by omega, by omega⟩)
        (not_mem_freeVars_and (hornDerivable_not_free rawE0Body_valid (by simp [Term.vars]; omega))
                              (hornDerivable_not_free rawE0Body_valid (by simp [Term.vars]; omega)))))))) hv2Γ)
    hv1q hv2q
    (not_mem_freeVars_and (by simp [Form.freeVars, consO_vars, Term.vars]; exact ⟨hv1a, by omega, by omega⟩)
      (not_mem_freeVars_and (hornDerivable_not_free rawE0Body_valid (by simp [Term.vars]; omega))
                            (hornDerivable_not_free rawE0Body_valid (by simp [Term.vars]; omega))))
    (not_mem_freeVars_and (by simp [Form.freeVars, consO_vars, Term.vars]; exact ⟨hv2a, by omega, by omega⟩)
      (not_mem_freeVars_and (hornDerivable_not_free rawE0Body_valid (by simp [Term.vars]; omega))
                            (hornDerivable_not_free rawE0Body_valid (by simp [Term.vars]; omega)))) ?_
  simp only [form_subst_and, Form.subst, consO_subst,
    isRawE0_subst (x := hv0) (Or.inl (by omega)), isRawE0_subst (x := hv1) (Or.inl (by omega)),
    Term.subst, ↓reduceIte, show hv1 ≠ hv0 by omega, show v1 ≠ hv1 by omega,
    term_subst_of_not_free a hv0 _ (termBelow_not_mem ha (by omega)),
    term_subst_of_not_free a hv1 _ (termBelow_not_mem ha (by omega))]
  exact weakSub (fun f hf => by
    rcases List.mem_cons.mp hf with rfl | hm
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hm)) hCons

theorem isRawE0_omegaPow {Γ : List Form} {e : Term} (he : TermBelow 800 e)
    (h : Prov Γ (IsRawE0 e)) : Prov Γ (IsRawE0 (omegaPowO e)) :=
  isRawE0_cons he (termBelow_zeroO 800) h isRawE0_zero
theorem isRawE0_one {Γ : List Form} : Prov Γ (IsRawE0 oneO) :=
  isRawE0_omegaPow (termBelow_zeroO 800) isRawE0_zero
theorem isRawE0_two {Γ : List Form} : Prov Γ (IsRawE0 twoO) :=
  isRawE0_cons (termBelow_zeroO 800) (termBelow_oneO 800) isRawE0_zero isRawE0_one
theorem isRawE0_three {Γ : List Form} : Prov Γ (IsRawE0 threeO) :=
  isRawE0_cons (termBelow_zeroO 800) (termBelow_twoO 800) isRawE0_zero isRawE0_two
theorem isRawE0_omega {Γ : List Form} : Prov Γ (IsRawE0 omegaO) :=
  isRawE0_omegaPow (termBelow_oneO 800) isRawE0_one
theorem isRawE0_omega2 {Γ : List Form} : Prov Γ (IsRawE0 omega2O) :=
  isRawE0_omegaPow (termBelow_twoO 800) isRawE0_two
theorem isRawE0_omega3 {Γ : List Form} : Prov Γ (IsRawE0 omega3O) :=
  isRawE0_omegaPow (termBelow_threeO 800) isRawE0_three

/-! ## 7b. `CmpO` & `LtO` Total Order Theory -/

/-- Unpack `CmpO a b r` into 4 clean cases with fresh variables `v1 < v2 < v3 < v4 < 800`. -/
theorem cmpO_cases {Γ : List Form} {a b r : Term} {q : Form} (v1 v2 v3 v4 : Nat)
    (ha : TermBelow 800 a) (hb : TermBelow 800 b) (hr : TermBelow 800 r)
    (hvlt : v1 < v2 ∧ v2 < v3 ∧ v3 < v4 ∧ v4 < 800)
    (hΓLow : ∀ y, 800 ≤ y → FreshInCtx y Γ) (hqLow : AllFreeBelow 800 q)
    (hvΓ : FreshInCtx v1 Γ ∧ FreshInCtx v2 Γ ∧ FreshInCtx v3 Γ ∧ FreshInCtx v4 Γ)
    (hvq : v1 ∉ q.freeVars ∧ v2 ∉ q.freeVars ∧ v3 ∉ q.freeVars ∧ v4 ∉ q.freeVars)
    (hva : v1 ∉ a.vars ∧ v2 ∉ a.vars ∧ v3 ∉ a.vars ∧ v4 ∉ a.vars)
    (hvb : v1 ∉ b.vars ∧ v2 ∉ b.vars ∧ v3 ∉ b.vars ∧ v4 ∉ b.vars)
    (hvr : v1 ∉ r.vars ∧ v2 ∉ r.vars ∧ v3 ∉ r.vars ∧ v4 ∉ r.vars)
    (h : Prov Γ (CmpO a b r))
    (hZZ : Prov (.and (.and (.eq a zeroO) (.eq b zeroO)) (.eq r (.succ .zero)) :: Γ) q)
    (hZC : Prov (.and (.eq a zeroO) (.and (.eq b (consO (.var v1) (.var v2))) (.eq r .zero)) :: Γ) q)
    (hCZ : Prov (.and (.eq a (consO (.var v1) (.var v2))) (.and (.eq b zeroO) (.eq r (.succ (.succ .zero)))) :: Γ) q)
    (hCC : Prov (.and (.eq a (consO (.var v1) (.var v2)))
                 (.and (.eq b (consO (.var v3) (.var v4)))
                   (.or (.and (.eq r .zero) (LtO (.var v1) (.var v3)))
                   (.or (.and (.eq r (.succ (.succ .zero))) (GtO (.var v1) (.var v3)))
                        (.and (EqO (.var v1) (.var v3)) (CmpO (.var v2) (.var v4) r))))) :: Γ) q) :
    Prov Γ q := by
  refine orE4 (cmpO_elim ha hb hr h) hZZ ?_ ?_ ?_
  · refine exE2_as hv0 hv1 v1 v2 (andEL (andER assumeHead)) ⟨by omega, by omega⟩ (by omega)
      (allBoundIn_eq _ _ _ _) (by omega) (by omega) (by omega)
      (freshInCtx_cons (by
        refine not_mem_freeVars_and (by simp [Form.freeVars, Term.vars]; exact termBelow_not_mem ha (by omega))
          (not_mem_freeVars_and (not_mem_freeVars_ex_self hv0 _)
            (by simp [Form.freeVars, Term.vars]; exact termBelow_not_mem hr (by omega)))) (hΓLow hv0 (by omega)))
      (freshInCtx_cons (by
        refine not_mem_freeVars_and (by simp [Form.freeVars, Term.vars]; exact termBelow_not_mem ha (by omega))
          (not_mem_freeVars_and (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex_self hv1 _)))
            (by simp [Form.freeVars, Term.vars]; exact termBelow_not_mem hr (by omega)))) (hΓLow hv1 (by omega)))
      (allFreeBelow_not_mem hqLow (by omega)) (allFreeBelow_not_mem hqLow (by omega))
      (freshInCtx_cons (by
        refine not_mem_freeVars_and (by simp [Form.freeVars, Term.vars]; exact hva.1)
          (not_mem_freeVars_and (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr
            (by simp [Form.freeVars, consO_vars, Term.vars]; exact ⟨hvb.1, by omega, by omega⟩)))))
            (by simp [Form.freeVars, Term.vars]; exact hvr.1))) hvΓ.1)
      (freshInCtx_cons (by
        refine not_mem_freeVars_and (by simp [Form.freeVars, Term.vars]; exact hva.2.1)
          (not_mem_freeVars_and (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr
            (by simp [Form.freeVars, consO_vars, Term.vars]; exact ⟨hvb.2.1, by omega, by omega⟩)))))
            (by simp [Form.freeVars, Term.vars]; exact hvr.2.1))) hvΓ.2.1)
      hvq.1 hvq.2.1
      (by simp [Form.freeVars, consO_vars, Term.vars]; exact ⟨hvb.1, by omega, by omega⟩)
      (by simp [Form.freeVars, consO_vars, Term.vars]; exact ⟨hvb.2.1, by omega, by omega⟩) ?_
    simp only [Form.subst, consO_subst, Term.subst, ↓reduceIte,
      show hv1 ≠ hv0 by omega, show v1 ≠ hv1 by omega,
      term_subst_of_not_free b hv0 _ (termBelow_not_mem hb (by omega)),
      term_subst_of_not_free b hv1 _ (termBelow_not_mem hb (by omega))]
    exact cut (andI (andEL (weakHead assumeHead)) (andI assumeHead (andER (andER (weakHead assumeHead)))))
      (weakSub (fun f hf => by
        rcases List.mem_cons.mp hf with rfl | hm
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hm))) hZC)
  · refine exE2_as hv0 hv1 v1 v2 (andEL assumeHead) ⟨by omega, by omega⟩ (by omega)
      (allBoundIn_eq _ _ _ _) (by omega) (by omega) (by omega)
      (freshInCtx_cons (by
        refine not_mem_freeVars_and (not_mem_freeVars_ex_self hv0 _)
          (not_mem_freeVars_and (by simp [Form.freeVars, Term.vars]; exact termBelow_not_mem hb (by omega))
            (by simp [Form.freeVars, Term.vars]; exact termBelow_not_mem hr (by omega)))) (hΓLow hv0 (by omega)))
      (freshInCtx_cons (by
        refine not_mem_freeVars_and (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex_self hv1 _)))
          (not_mem_freeVars_and (by simp [Form.freeVars, Term.vars]; exact termBelow_not_mem hb (by omega))
            (by simp [Form.freeVars, Term.vars]; exact termBelow_not_mem hr (by omega)))) (hΓLow hv1 (by omega)))
      (allFreeBelow_not_mem hqLow (by omega)) (allFreeBelow_not_mem hqLow (by omega))
      (freshInCtx_cons (by
        refine not_mem_freeVars_and (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr
            (by simp [Form.freeVars, consO_vars, Term.vars]; exact ⟨hva.1, by omega, by omega⟩)))))
          (not_mem_freeVars_and (by simp [Form.freeVars, Term.vars]; exact hvb.1)
            (by simp [Form.freeVars, Term.vars]; exact hvr.1))) hvΓ.1)
      (freshInCtx_cons (by
        refine not_mem_freeVars_and (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr
            (by simp [Form.freeVars, consO_vars, Term.vars]; exact ⟨hva.2.1, by omega, by omega⟩)))))
          (not_mem_freeVars_and (by simp [Form.freeVars, Term.vars]; exact hvb.2.1)
            (by simp [Form.freeVars, Term.vars]; exact hvr.2.1))) hvΓ.2.1)
      hvq.1 hvq.2.1
      (by simp [Form.freeVars, consO_vars, Term.vars]; exact ⟨hva.1, by omega, by omega⟩)
      (by simp [Form.freeVars, consO_vars, Term.vars]; exact ⟨hva.2.1, by omega, by omega⟩) ?_
    simp only [Form.subst, consO_subst, Term.subst, ↓reduceIte,
      show hv1 ≠ hv0 by omega, show v1 ≠ hv1 by omega,
      term_subst_of_not_free a hv0 _ (termBelow_not_mem ha (by omega)),
      term_subst_of_not_free a hv1 _ (termBelow_not_mem ha (by omega))]
    exact cut (andI assumeHead (andER (weakHead assumeHead)))
      (weakSub (fun f hf => by
        rcases List.mem_cons.mp hf with rfl | hm
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hm))) hCZ)
  · have hPnf : ∀ v, v < 800 → v ∉ a.vars → v ∉ b.vars → v ∉ r.vars →
        v ∉ (Form.and (.eq a (consO (.var hv0) (.var hv1)))
              (.and (.eq b (consO (.var hv2) (.var hv3)))
                (.or (.and (.eq r .zero) (LtO (.var hv0) (.var hv2)))
                (.or (.and (.eq r (.succ (.succ .zero))) (GtO (.var hv0) (.var hv2)))
                     (.and (EqO (.var hv0) (.var hv2)) (CmpO (.var hv1) (.var hv3) r)))))).freeVars := by
      intro v hv ha' hb' hr'
      exact not_mem_freeVars_and (by simp [Form.freeVars, consO_vars, Term.vars]; exact ⟨ha', by omega, by omega⟩)
        (not_mem_freeVars_and (by simp [Form.freeVars, consO_vars, Term.vars]; exact ⟨hb', by omega, by omega⟩)
          (not_mem_freeVars_or
            (not_mem_freeVars_and (by simp [Form.freeVars, Term.vars]; exact hr')
              (hornDerivable_not_free cmpBody_valid (by simp [pair3T_vars, Term.vars]; omega)))
            (not_mem_freeVars_or
              (not_mem_freeVars_and (by simp [Form.freeVars, Term.vars]; exact hr')
                (hornDerivable_not_free cmpBody_valid (by simp [pair3T_vars, Term.vars]; omega)))
              (not_mem_freeVars_and
                (hornDerivable_not_free cmpBody_valid (by simp [pair3T_vars, Term.vars]; omega))
                (hornDerivable_not_free cmpBody_valid (by simp [pair3T_vars, Term.vars]; exact ⟨by omega, by omega, hr'⟩))))))
    refine exE4_as hv0 hv1 hv2 hv3 v1 v2 v3 v4 assumeHead
      ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ ⟨by omega, by omega, by omega⟩
      (allBoundIn_and (allBoundIn_eq _ _ _ _) (allBoundIn_and (allBoundIn_eq _ _ _ _)
        (allBoundIn_or (allBoundIn_and (allBoundIn_eq _ _ _ _) (hornDerivable_boundIn cmpBody_valid _))
        (allBoundIn_or (allBoundIn_and (allBoundIn_eq _ _ _ _) (hornDerivable_boundIn cmpBody_valid _))
          (allBoundIn_and (hornDerivable_boundIn cmpBody_valid _) (hornDerivable_boundIn cmpBody_valid _))))))
      hvlt
      ⟨freshInCtx_cons (not_mem_freeVars_ex_self hv0 _) (hΓLow hv0 (by omega)),
       freshInCtx_cons (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex_self hv1 _))) (hΓLow hv1 (by omega)),
       freshInCtx_cons (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex_self hv2 _))))) (hΓLow hv2 (by omega)),
       freshInCtx_cons (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex_self hv3 _))))))) (hΓLow hv3 (by omega))⟩
      ⟨allFreeBelow_not_mem hqLow (by omega), allFreeBelow_not_mem hqLow (by omega),
       allFreeBelow_not_mem hqLow (by omega), allFreeBelow_not_mem hqLow (by omega)⟩
      ⟨freshInCtx_cons (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (hPnf v1 (by omega) hva.1 hvb.1 hvr.1))))))))) hvΓ.1,
       freshInCtx_cons (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (hPnf v2 (by omega) hva.2.1 hvb.2.1 hvr.2.1))))))))) hvΓ.2.1,
       freshInCtx_cons (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (hPnf v3 (by omega) hva.2.2.1 hvb.2.2.1 hvr.2.2.1))))))))) hvΓ.2.2.1,
       freshInCtx_cons (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (hPnf v4 (by omega) hva.2.2.2 hvb.2.2.2 hvr.2.2.2))))))))) hvΓ.2.2.2⟩
      hvq
      ⟨hPnf v1 (by omega) hva.1 hvb.1 hvr.1, hPnf v2 (by omega) hva.2.1 hvb.2.1 hvr.2.1,
       hPnf v3 (by omega) hva.2.2.1 hvb.2.2.1 hvr.2.2.1, hPnf v4 (by omega) hva.2.2.2 hvb.2.2.2 hvr.2.2.2⟩ ?_
    simp only [form_subst_and, form_subst_or, Form.subst, consO_subst,
      cmpO_subst (x := hv0) (Or.inl (by omega)), cmpO_subst (x := hv1) (Or.inl (by omega)),
      cmpO_subst (x := hv2) (Or.inl (by omega)), cmpO_subst (x := hv3) (Or.inl (by omega)),
      Term.subst, ↓reduceIte,
      show hv1 ≠ hv0 by omega, show hv2 ≠ hv0 by omega, show hv3 ≠ hv0 by omega,
      show hv2 ≠ hv1 by omega, show hv3 ≠ hv1 by omega, show hv3 ≠ hv2 by omega,
      show v1 ≠ hv1 by omega, show v1 ≠ hv2 by omega, show v1 ≠ hv3 by omega,
      show v2 ≠ hv2 by omega, show v2 ≠ hv3 by omega, show v3 ≠ hv3 by omega,
      term_subst_of_not_free a hv0 _ (termBelow_not_mem ha (by omega)),
      term_subst_of_not_free a hv1 _ (termBelow_not_mem ha (by omega)),
      term_subst_of_not_free a hv2 _ (termBelow_not_mem ha (by omega)),
      term_subst_of_not_free a hv3 _ (termBelow_not_mem ha (by omega)),
      term_subst_of_not_free b hv0 _ (termBelow_not_mem hb (by omega)),
      term_subst_of_not_free b hv1 _ (termBelow_not_mem hb (by omega)),
      term_subst_of_not_free b hv2 _ (termBelow_not_mem hb (by omega)),
      term_subst_of_not_free b hv3 _ (termBelow_not_mem hb (by omega)),
      term_subst_of_not_free r hv0 _ (termBelow_not_mem hr (by omega)),
      term_subst_of_not_free r hv1 _ (termBelow_not_mem hr (by omega)),
      term_subst_of_not_free r hv2 _ (termBelow_not_mem hr (by omega)),
      term_subst_of_not_free r hv3 _ (termBelow_not_mem hr (by omega))]
    exact weakSub (fun f hf => by
      rcases List.mem_cons.mp hf with rfl | hm
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hm)) hCC

/-- Reflexivity of `EqO` on `IsRawE0`, by `strongInd1`! -/
theorem cmpO_eq_refl_closed :
    Derives (.all 0 (.imp (IsRawE0 (.var 0)) (EqO (.var 0) (.var 0)))) := by
  let F : Form := .imp (IsRawE0 (.var 0)) (EqO (.var 0) (.var 0))
  have hBF : ValidIndBound F := validIndBound_of_boundIn
    (allBoundIn_imp (hornDerivable_boundIn rawE0Body_valid _) (hornDerivable_boundIn cmpBody_valid _))
  have hF1 : AllFreeBelow 1 F :=
    allFreeBelow_imp (allFreeBelow_horn rawE0Body_valid (termBelow_var (by omega)))
      (allFreeBelow_horn cmpBody_valid (termBelow_pair3T (termBelow_var (by omega)) (termBelow_var (by omega)) (termBelow_succ (termBelow_zero 1))))
  have hFF : AllFreeBelow 700 F := allFreeBelow_mono (by omega) hF1
  refine strongInd1 hBF (impI ?_)
  have hIHLow := allFreeBelow_IH1 hF1
  refine isRawE0_cases 1 2 (termBelow_var (by omega)) (by omega) (by omega) (by omega)
    (fun y hy => freshInCtx_cons (allFreeBelow_not_mem (N := 800) (allFreeBelow_horn rawE0Body_valid (termBelow_var (by omega))) hy)
      (freshInCtx_cons (allFreeBelow_not_mem (N := 800) (allFreeBelow_mono (by omega) hIHLow) hy) (freshInCtx_nil _)))
    (allFreeBelow_horn cmpBody_valid (termBelow_pair3T (termBelow_var (by omega)) (termBelow_var (by omega)) (termBelow_succ (termBelow_zero 800))))
    (freshInCtx_cons (hornDerivable_not_free rawE0Body_valid (by simp [Term.vars]))
      (freshInCtx_cons (allFreeBelow_not_mem (N := 1) hIHLow (by omega)) (freshInCtx_nil _)))
    (freshInCtx_cons (hornDerivable_not_free rawE0Body_valid (by simp [Term.vars]))
      (freshInCtx_cons (allFreeBelow_not_mem (N := 1) hIHLow (by omega)) (freshInCtx_nil _)))
    (hornDerivable_not_free cmpBody_valid (by simp [pair3T_vars, Term.vars]))
    (hornDerivable_not_free cmpBody_valid (by simp [pair3T_vars, Term.vars]))
    (by simp [Term.vars]) (by simp [Term.vars]) assumeHead ?_ ?_
  · exact cmpO_congr (termBelow_zeroO 800) (termBelow_zeroO 800) (termBelow_succ (termBelow_zero 800))
      (termBelow_var (by omega)) (termBelow_var (by omega)) (termBelow_succ (termBelow_zero 800))
      (eqSymm assumeHead) (eqSymm assumeHead) (eqRefl _) cmpO_zero_zero
  · let Δ : List Form := [.and (.eq (.var 0) (consO (.var 1) (.var 2)))
        (.and (IsRawE0 (.var 1)) (IsRawE0 (.var 2))),
      IsRawE0 (.var 0), .all 790 (.imp (.lt (.var 790) (.var 0)) (F.subst 0 (.var 790)))]
    have hEq : Prov Δ (.eq (.var 0) (consO (.var 1) (.var 2))) := andEL assumeHead
    have hLt1 : Prov Δ (.lt (.var 1) (.var 0)) := ltRwR (.var 1) (eqSymm hEq) (consO_head_lt (.var 1) (.var 2))
    have hLt2 : Prov Δ (.lt (.var 2) (.var 0)) := ltRwR (.var 2) (eqSymm hEq) (consO_tail_lt (.var 1) (.var 2))
    have hIH1 := useIH1 hBF hFF (Γ := Δ) (weakHead (weakHead assumeHead)) (termBelow_var (by omega)) hLt1
    simp only [F, Form.subst, isRawE0_subst (x := 0) (Or.inl (by omega)),
      cmpO_subst (x := 0) (Or.inl (by omega)), Term.subst, ↓reduceIte] at hIH1
    have hIH2 := useIH1 hBF hFF (Γ := Δ) (weakHead (weakHead assumeHead)) (termBelow_var (by omega)) hLt2
    simp only [F, Form.subst, isRawE0_subst (x := 0) (Or.inl (by omega)),
      cmpO_subst (x := 0) (Or.inl (by omega)), Term.subst, ↓reduceIte] at hIH2
    have hC : Prov Δ (EqO (consO (.var 1) (.var 2)) (consO (.var 1) (.var 2))) :=
      cmpO_cons_cons (termBelow_var (by omega)) (termBelow_var (by omega))
        (termBelow_var (by omega)) (termBelow_var (by omega)) (termBelow_succ (termBelow_zero 800))
        (orIR (orIR (andI (impE hIH1 (andEL (andER assumeHead))) (impE hIH2 (andER (andER assumeHead))))))
    exact cmpO_congr (termBelow_consO (termBelow_var (by omega)) (termBelow_var (by omega)))
      (termBelow_consO (termBelow_var (by omega)) (termBelow_var (by omega)))
      (termBelow_succ (termBelow_zero 800))
      (termBelow_var (by omega)) (termBelow_var (by omega)) (termBelow_succ (termBelow_zero 800))
      (eqSymm hEq) (eqSymm hEq) (eqRefl _) hC

theorem cmpO_eq_refl {Γ : List Form} {a : Term} (ha : TermBelow 800 a)
    (h : Prov Γ (IsRawE0 a)) : Prov Γ (EqO a a) := by
  have hi := inst0 (Γ := Γ) cmpO_eq_refl_closed
    (allBoundIn_imp (hornDerivable_boundIn rawE0Body_valid _) (hornDerivable_boundIn cmpBody_valid _)) ha
  simp only [Form.subst, isRawE0_subst (x := 0) (Or.inl (by omega)),
    cmpO_subst (x := 0) (Or.inl (by omega)), Term.subst, ↓reduceIte] at hi
  exact impE hi h

/-- Combined flip / equality / result-in-`{0,1,2}` properties of `CmpO`. -/
def CmpProps (a b r : Term) : Form :=
  .and (.imp (.eq r .zero) (GtO b a))
  (.and (.imp (.eq r (.succ .zero)) (.and (.eq a b) (EqO b a)))
  (.and (.imp (.eq r (.succ (.succ .zero))) (LtO b a))
        (.or (.eq r .zero) (.or (.eq r (.succ .zero)) (.eq r (.succ (.succ .zero)))))))

theorem cmpProps_boundIn (a b r : Term) : AllBoundIn 800 906 (CmpProps a b r) :=
  allBoundIn_and (allBoundIn_imp (allBoundIn_eq _ _ _ _) (hornDerivable_boundIn cmpBody_valid _))
  (allBoundIn_and (allBoundIn_imp (allBoundIn_eq _ _ _ _) (allBoundIn_and (allBoundIn_eq _ _ _ _) (hornDerivable_boundIn cmpBody_valid _)))
  (allBoundIn_and (allBoundIn_imp (allBoundIn_eq _ _ _ _) (hornDerivable_boundIn cmpBody_valid _))
    (allBoundIn_or (allBoundIn_eq _ _ _ _) (allBoundIn_or (allBoundIn_eq _ _ _ _) (allBoundIn_eq _ _ _ _)))))

theorem cmpProps_freeBelow {N : Nat} {a b r : Term}
    (ha : TermBelow N a) (hb : TermBelow N b) (hr : TermBelow N r) :
    AllFreeBelow N (CmpProps a b r) :=
  allFreeBelow_and (allFreeBelow_imp (allFreeBelow_eq hr (termBelow_zero N))
      (allFreeBelow_horn cmpBody_valid (termBelow_pair3T hb ha (termBelow_succ (termBelow_succ (termBelow_zero N))))))
  (allFreeBelow_and (allFreeBelow_imp (allFreeBelow_eq hr (termBelow_succ (termBelow_zero N)))
      (allFreeBelow_and (allFreeBelow_eq ha hb) (allFreeBelow_horn cmpBody_valid (termBelow_pair3T hb ha (termBelow_succ (termBelow_zero N))))))
  (allFreeBelow_and (allFreeBelow_imp (allFreeBelow_eq hr (termBelow_succ (termBelow_succ (termBelow_zero N))))
      (allFreeBelow_horn cmpBody_valid (termBelow_pair3T hb ha (termBelow_zero N))))
    (allFreeBelow_or (allFreeBelow_eq hr (termBelow_zero N))
      (allFreeBelow_or (allFreeBelow_eq hr (termBelow_succ (termBelow_zero N)))
        (allFreeBelow_eq hr (termBelow_succ (termBelow_succ (termBelow_zero N))))))))

theorem cmpProps_subst {x : Nat} (hx : x < 900 ∨ 906 ≤ x) (a b r s : Term) :
    (CmpProps a b r).subst x s = CmpProps (a.subst x s) (b.subst x s) (r.subst x s) := by
  simp only [CmpProps, form_subst_and, form_subst_or, Form.subst, Term.subst, cmpO_subst hx]

theorem cmpProps_freeVars {a b r : Term} {z : Nat} (hz : z ∈ (CmpProps a b r).freeVars) :
    z ∈ a.vars ∨ z ∈ b.vars ∨ z ∈ r.vars := by
  simp only [CmpProps, Form.and, Form.or, Form.freeVars, List.mem_append, Term.vars, List.not_mem_nil, or_false] at hz
  have hC : ∀ x y w, z ∈ (CmpO x y w).freeVars → z ∈ x.vars ∨ z ∈ y.vars ∨ z ∈ w.vars := fun x y w hm =>
    (pair3T_vars x y w z).mp (hornDerivable_freeVars cmpBody_valid _ z hm)
  rcases hz with (hr | h1) | ((hr | ((ha | hb) | h2)) | ((hr | h3) | (hr | (hr | hr))))
  · exact Or.inr (Or.inr hr)
  · rcases hC _ _ _ h1 with hb | ha | h0; exact Or.inr (Or.inl hb); exact Or.inl ha; simp [Term.vars] at h0
  · exact Or.inr (Or.inr hr)
  · exact Or.inl ha
  · exact Or.inr (Or.inl hb)
  · rcases hC _ _ _ h2 with hb | ha | h0; exact Or.inr (Or.inl hb); exact Or.inl ha; simp [Term.vars] at h0
  · exact Or.inr (Or.inr hr)
  · rcases hC _ _ _ h3 with hb | ha | h0; exact Or.inr (Or.inl hb); exact Or.inl ha; simp [Term.vars] at h0
  · exact Or.inr (Or.inr hr)
  · exact Or.inr (Or.inr hr)
  · exact Or.inr (Or.inr hr)

theorem cmpO_props_closed :
    Derives (.all 0 (.all 1 (.all 2 (.imp (CmpO (.var 0) (.var 1) (.var 2))
      (CmpProps (.var 0) (.var 1) (.var 2)))))) := by
  let F : Form := .all 700 (.imp (CmpO (.var 0) (.var 1) (.var 700)) (CmpProps (.var 0) (.var 1) (.var 700)))
  have hBF : ValidIndBound F :=
    validIndBound_all ⟨by omega, by omega⟩ (validIndBound_of_boundIn
      (allBoundIn_imp (hornDerivable_boundIn cmpBody_valid _) (cmpProps_boundIn _ _ _)))
  have hFF : AllFreeBelow 2 F := allFreeBelow_all fun z hz => by
    simp only [Form.freeVars, List.mem_append] at hz
    rcases hz with h1 | h2
    · have := (pair3T_vars _ _ _ z).mp (hornDerivable_freeVars cmpBody_valid _ z h1)
      simp only [Term.vars, List.mem_singleton] at this; omega
    · have := cmpProps_freeVars h2
      simp only [Term.vars, List.mem_singleton] at this; omega
  have hMain : Derives (.all 0 (.all 1 F)) := by
    refine strongIndSum2 hBF hFF ?_
    have hIHLow := allFreeBelow_IH2 hFF
    refine allI 700 (freshInCtx_cons (allFreeBelow_not_mem (N := 2) hIHLow (by omega)) (freshInCtx_nil _)) (impI ?_)
    have hCmpNF : ∀ v, v < 700 → v ≠ 0 → v ≠ 1 → v ∉ (CmpO (.var 0) (.var 1) (.var 700)).freeVars := fun v hv h0 h1 =>
      hornDerivable_not_free cmpBody_valid (by simp [pair3T_vars, Term.vars]; omega)
    have hPropNF : ∀ v, v < 700 → v ≠ 0 → v ≠ 1 → v ∉ (CmpProps (.var 0) (.var 1) (.var 700)).freeVars := fun v hv h0 h1 hm => by
      have := cmpProps_freeVars hm; simp only [Term.vars, List.mem_singleton] at this; omega
    refine cmpO_cases 10 11 12 13 (termBelow_var (by omega)) (termBelow_var (by omega)) (termBelow_var (by omega))
      ⟨by omega, by omega, by omega, by omega⟩
      (fun y hy => freshInCtx_cons (allFreeBelow_not_mem (N := 800) (allFreeBelow_horn cmpBody_valid
          (termBelow_pair3T (termBelow_var (by omega)) (termBelow_var (by omega)) (termBelow_var (by omega)))) hy)
        (freshInCtx_cons (allFreeBelow_not_mem (N := 800) (allFreeBelow_mono (by omega) hIHLow) hy) (freshInCtx_nil _)))
      (cmpProps_freeBelow (termBelow_var (by omega)) (termBelow_var (by omega)) (termBelow_var (by omega)))
      ⟨freshInCtx_cons (hCmpNF 10 (by omega) (by omega) (by omega)) (freshInCtx_cons (allFreeBelow_not_mem (N := 2) hIHLow (by omega)) (freshInCtx_nil _)),
       freshInCtx_cons (hCmpNF 11 (by omega) (by omega) (by omega)) (freshInCtx_cons (allFreeBelow_not_mem (N := 2) hIHLow (by omega)) (freshInCtx_nil _)),
       freshInCtx_cons (hCmpNF 12 (by omega) (by omega) (by omega)) (freshInCtx_cons (allFreeBelow_not_mem (N := 2) hIHLow (by omega)) (freshInCtx_nil _)),
       freshInCtx_cons (hCmpNF 13 (by omega) (by omega) (by omega)) (freshInCtx_cons (allFreeBelow_not_mem (N := 2) hIHLow (by omega)) (freshInCtx_nil _))⟩
      ⟨hPropNF 10 (by omega) (by omega) (by omega), hPropNF 11 (by omega) (by omega) (by omega),
       hPropNF 12 (by omega) (by omega) (by omega), hPropNF 13 (by omega) (by omega) (by omega)⟩
      ⟨by simp [Term.vars], by simp [Term.vars], by simp [Term.vars], by simp [Term.vars]⟩
      ⟨by simp [Term.vars], by simp [Term.vars], by simp [Term.vars], by simp [Term.vars]⟩
      ⟨by simp [Term.vars], by simp [Term.vars], by simp [Term.vars], by simp [Term.vars]⟩
      assumeHead ?_ ?_ ?_ ?_
    · -- Case 0 = 0, 1 = 0, 700 = 1
      refine andI (impI (botE (negE (succNeZero .zero) (eqTrans (eqSymm (andER (weakHead assumeHead))) assumeHead))))
        (andI (impI (andI (eqTrans (andEL (andEL (weakHead assumeHead))) (eqSymm (andER (andEL (weakHead assumeHead)))))
          (cmpO_congr (termBelow_zeroO 800) (termBelow_zeroO 800) (termBelow_succ (termBelow_zero 800))
            (termBelow_var (by omega)) (termBelow_var (by omega)) (termBelow_succ (termBelow_zero 800))
            (eqSymm (andER (andEL (weakHead assumeHead)))) (eqSymm (andEL (andEL (weakHead assumeHead))))
            (eqRefl _) cmpO_zero_zero)))
        (andI (impI (botE (negE one_ne_two (eqTrans (eqSymm (andER (weakHead assumeHead))) assumeHead))))
          (orIR (orIL (andER assumeHead)))))
    · -- Case 0 = 0, 1 = consO 10 11, 700 = 0
      refine andI (impI (cmpO_congr
          (termBelow_consO (termBelow_var (by omega)) (termBelow_var (by omega))) (termBelow_zeroO 800)
          (termBelow_succ (termBelow_succ (termBelow_zero 800)))
          (termBelow_var (by omega)) (termBelow_var (by omega)) (termBelow_succ (termBelow_succ (termBelow_zero 800)))
          (eqSymm (andEL (andER (weakHead assumeHead)))) (eqSymm (andEL (weakHead assumeHead))) (eqRefl _)
          (cmpO_cons_zero (termBelow_var (by omega)) (termBelow_var (by omega)))))
        (andI (impI (botE (negE zero_ne_one (eqTrans (eqSymm (andER (andER (weakHead assumeHead)))) assumeHead))))
        (andI (impI (botE (negE zero_ne_two (eqTrans (eqSymm (andER (andER (weakHead assumeHead)))) assumeHead))))
          (orIL (andER (andER assumeHead)))))
    · -- Case 0 = consO 10 11, 1 = 0, 700 = 2
      refine andI (impI (botE (negE zero_ne_two (eqTrans (eqSymm assumeHead) (andER (andER (weakHead assumeHead)))))))
        (andI (impI (botE (negE one_ne_two (eqTrans (eqSymm assumeHead) (andER (andER (weakHead assumeHead)))))))
        (andI (impI (cmpO_congr
          (termBelow_zeroO 800) (termBelow_consO (termBelow_var (by omega)) (termBelow_var (by omega))) (termBelow_zero 800)
          (termBelow_var (by omega)) (termBelow_var (by omega)) (termBelow_zero 800)
          (eqSymm (andEL (andER (weakHead assumeHead)))) (eqSymm (andEL (weakHead assumeHead))) (eqRefl _)
          (cmpO_zero_cons (termBelow_var (by omega)) (termBelow_var (by omega)))))
          (orIR (orIR (andER (andER assumeHead))))))
    · -- Case 0 = consO 10 11, 1 = consO 12 13
      haveP hLtE := ltRwR (.add (.var 10) (.var 12)) (congrAdd (eqSymm (andEL assumeHead)) (eqSymm (andEL (andER assumeHead))))
        (addLtAdd (consO_head_lt (.var 10) (.var 11)) (consO_head_lt (.var 12) (.var 13)))
      haveP hLtT := ltRwR (.add (.var 11) (.var 13)) (congrAdd (eqSymm (andEL assumeHead)) (eqSymm (andEL (andER assumeHead))))
        (addLtAdd (consO_tail_lt (.var 10) (.var 11)) (consO_tail_lt (.var 12) (.var 13)))
      haveP hIHE := useIH2 hBF (weakHead (weakHead assumeHead)) (termBelow_var (by omega)) (termBelow_var (by omega)) hLtE
      simp only [F, Form.subst, cmpO_subst (x := 0) (Or.inl (by omega)), cmpO_subst (x := 1) (Or.inl (by omega)),
        cmpO_subst (x := 790) (Or.inl (by omega)), cmpO_subst (x := 791) (Or.inl (by omega)),
        cmpProps_subst (x := 0) (Or.inl (by omega)), cmpProps_subst (x := 1) (Or.inl (by omega)),
        cmpProps_subst (x := 790) (Or.inl (by omega)), cmpProps_subst (x := 791) (Or.inl (by omega)),
        Term.subst, ↓reduceIte,
        show (700 : Nat) ≠ 0 by omega, show (700 : Nat) ≠ 1 by omega, show (700 : Nat) ≠ 790 by omega, show (700 : Nat) ≠ 791 by omega,
        show (1 : Nat) ≠ 0 by omega, show (790 : Nat) ≠ 1 by omega, show (791 : Nat) ≠ 790 by omega, show (10 : Nat) ≠ 791 by omega] at hIHE
      haveP hIHT := useIH2 hBF (weakHead (weakHead assumeHead)) (termBelow_var (by omega)) (termBelow_var (by omega)) hLtT
      simp only [F, Form.subst, cmpO_subst (x := 0) (Or.inl (by omega)), cmpO_subst (x := 1) (Or.inl (by omega)),
        cmpO_subst (x := 790) (Or.inl (by omega)), cmpO_subst (x := 791) (Or.inl (by omega)),
        cmpProps_subst (x := 0) (Or.inl (by omega)), cmpProps_subst (x := 1) (Or.inl (by omega)),
        cmpProps_subst (x := 790) (Or.inl (by omega)), cmpProps_subst (x := 791) (Or.inl (by omega)),
        Term.subst, ↓reduceIte,
        show (700 : Nat) ≠ 0 by omega, show (700 : Nat) ≠ 1 by omega, show (700 : Nat) ≠ 790 by omega, show (700 : Nat) ≠ 791 by omega,
        show (1 : Nat) ≠ 0 by omega, show (790 : Nat) ≠ 1 by omega, show (791 : Nat) ≠ 790 by omega, show (11 : Nat) ≠ 791 by omega] at hIHT
      refine orE3 (andER (andER assumeHead)) ?_ ?_ ?_
      · -- Subcase 4a: 700 = 0 ∧ LtO 10 12
        haveP hPE0 := allE 700 .zero (.imp (CmpO (.var 10) (.var 12) (.var 700)) (CmpProps (.var 10) (.var 12) (.var 700)))
          (safe_of_boundIn_below (allBoundIn_imp (hornDerivable_boundIn cmpBody_valid _) (cmpProps_boundIn _ _ _)) (termBelow_zero 800))
          (weakHead hIHE)
        simp only [Form.subst, cmpO_subst (x := 700) (Or.inl (by omega)), cmpProps_subst (x := 700) (Or.inl (by omega)),
          Term.subst, ↓reduceIte, show (10 : Nat) ≠ 700 by omega, show (12 : Nat) ≠ 700 by omega] at hPE0
        haveP hGt12_10 := impE (andEL (impE hPE0 (andER assumeHead))) (eqRefl .zero)
        haveP hGt1_0 := cmpO_congr (termBelow_consO (termBelow_var (by omega)) (termBelow_var (by omega)))
          (termBelow_consO (termBelow_var (by omega)) (termBelow_var (by omega)))
          (termBelow_succ (termBelow_succ (termBelow_zero 800)))
          (termBelow_var (by omega)) (termBelow_var (by omega)) (termBelow_succ (termBelow_succ (termBelow_zero 800)))
          (eqSymm (andEL (andER (weakHead assumeHead)))) (eqSymm (andEL (weakHead assumeHead))) (eqRefl _)
          (cmpO_cons_cons (termBelow_var (by omega)) (termBelow_var (by omega))
            (termBelow_var (by omega)) (termBelow_var (by omega)) (termBelow_succ (termBelow_succ (termBelow_zero 800)))
            (orIR (orIL (andI (eqRefl _) hGt12_10))))
        refine andI (impI (weakHead hGt1_0))
          (andI (impI (botE (negE zero_ne_one (eqTrans (eqSymm (andEL (weakHead assumeHead))) assumeHead))))
          (andI (impI (botE (negE zero_ne_two (eqTrans (eqSymm (andEL (weakHead assumeHead))) assumeHead))))
            (orIL (andEL assumeHead))))
      · -- Subcase 4b: 700 = 2 ∧ GtO 10 12
        haveP hPE2 := allE 700 (.succ (.succ .zero)) (.imp (CmpO (.var 10) (.var 12) (.var 700)) (CmpProps (.var 10) (.var 12) (.var 700)))
          (safe_of_boundIn_below (allBoundIn_imp (hornDerivable_boundIn cmpBody_valid _) (cmpProps_boundIn _ _ _))
            (termBelow_succ (termBelow_succ (termBelow_zero 800))))
          (weakHead hIHE)
        simp only [Form.subst, cmpO_subst (x := 700) (Or.inl (by omega)), cmpProps_subst (x := 700) (Or.inl (by omega)),
          Term.subst, ↓reduceIte, show (10 : Nat) ≠ 700 by omega, show (12 : Nat) ≠ 700 by omega] at hPE2
        haveP hLt12_10 := impE (andEL (andER (andER (impE hPE2 (andER assumeHead))))) (eqRefl _)
        haveP hLt1_0 := cmpO_congr (termBelow_consO (termBelow_var (by omega)) (termBelow_var (by omega)))
          (termBelow_consO (termBelow_var (by omega)) (termBelow_var (by omega))) (termBelow_zero 800)
          (termBelow_var (by omega)) (termBelow_var (by omega)) (termBelow_zero 800)
          (eqSymm (andEL (andER (weakHead assumeHead)))) (eqSymm (andEL (weakHead assumeHead))) (eqRefl _)
          (cmpO_cons_cons (termBelow_var (by omega)) (termBelow_var (by omega))
            (termBelow_var (by omega)) (termBelow_var (by omega)) (termBelow_zero 800)
            (orIL (andI (eqRefl _) hLt12_10)))
        refine andI (impI (botE (negE zero_ne_two (eqTrans (eqSymm assumeHead) (andEL (weakHead assumeHead))))))
          (andI (impI (botE (negE one_ne_two (eqTrans (eqSymm assumeHead) (andEL (weakHead assumeHead))))))
          (andI (impI (weakHead hLt1_0)) (orIR (orIR (andEL assumeHead)))))
      · -- Subcase 4c: EqO 10 12 ∧ CmpO 11 13 700
        haveP hPE1 := allE 700 (.succ .zero) (.imp (CmpO (.var 10) (.var 12) (.var 700)) (CmpProps (.var 10) (.var 12) (.var 700)))
          (safe_of_boundIn_below (allBoundIn_imp (hornDerivable_boundIn cmpBody_valid _) (cmpProps_boundIn _ _ _))
            (termBelow_succ (termBelow_zero 800)))
          (weakHead hIHE)
        simp only [Form.subst, cmpO_subst (x := 700) (Or.inl (by omega)), cmpProps_subst (x := 700) (Or.inl (by omega)),
          Term.subst, ↓reduceIte, show (10 : Nat) ≠ 700 by omega, show (12 : Nat) ≠ 700 by omega] at hPE1
        haveP hE10_12 := impE (andEL (andER (impE hPE1 (andEL assumeHead)))) (eqRefl _)
        haveP hPT := impE (allE_self 700 _ (weakHead hIHT)) (andER assumeHead)
        refine andI (impI ?_) (andI (impI ?_) (andI (impI ?_) (andER (andER (andER hPT)))))
        · exact cmpO_congr (termBelow_consO (termBelow_var (by omega)) (termBelow_var (by omega)))
            (termBelow_consO (termBelow_var (by omega)) (termBelow_var (by omega)))
            (termBelow_succ (termBelow_succ (termBelow_zero 800)))
            (termBelow_var (by omega)) (termBelow_var (by omega)) (termBelow_succ (termBelow_succ (termBelow_zero 800)))
            (eqSymm (andEL (andER (weakHead (weakHead assumeHead))))) (eqSymm (andEL (weakHead (weakHead assumeHead)))) (eqRefl _)
            (cmpO_cons_cons (termBelow_var (by omega)) (termBelow_var (by omega))
              (termBelow_var (by omega)) (termBelow_var (by omega)) (termBelow_succ (termBelow_succ (termBelow_zero 800)))
              (orIR (orIR (andI (andER (weakHead hE10_12)) (impE (andEL (weakHead hPT)) assumeHead)))))
        · haveP hT1 := impE (andEL (andER (weakHead hPT))) assumeHead
          refine andI (eqTrans (andEL (weakHead (weakHead assumeHead)))
            (eqTrans (consO_congr (andEL (weakHead hE10_12)) (andEL hT1)) (eqSymm (andEL (andER (weakHead (weakHead assumeHead))))))) ?_
          exact cmpO_congr (termBelow_consO (termBelow_var (by omega)) (termBelow_var (by omega)))
            (termBelow_consO (termBelow_var (by omega)) (termBelow_var (by omega))) (termBelow_succ (termBelow_zero 800))
            (termBelow_var (by omega)) (termBelow_var (by omega)) (termBelow_succ (termBelow_zero 800))
            (eqSymm (andEL (andER (weakHead (weakHead assumeHead))))) (eqSymm (andEL (weakHead (weakHead assumeHead)))) (eqRefl _)
            (cmpO_cons_cons (termBelow_var (by omega)) (termBelow_var (by omega))
              (termBelow_var (by omega)) (termBelow_var (by omega)) (termBelow_succ (termBelow_zero 800))
              (orIR (orIR (andI (andER (weakHead hE10_12)) (andER hT1)))))
        · exact cmpO_congr (termBelow_consO (termBelow_var (by omega)) (termBelow_var (by omega)))
            (termBelow_consO (termBelow_var (by omega)) (termBelow_var (by omega))) (termBelow_zero 800)
            (termBelow_var (by omega)) (termBelow_var (by omega)) (termBelow_zero 800)
            (eqSymm (andEL (andER (weakHead (weakHead assumeHead))))) (eqSymm (andEL (weakHead (weakHead assumeHead)))) (eqRefl _)
            (cmpO_cons_cons (termBelow_var (by omega)) (termBelow_var (by omega))
              (termBelow_var (by omega)) (termBelow_var (by omega)) (termBelow_zero 800)
              (orIR (orIR (andI (andER (weakHead hE10_12)) (impE (andEL (andER (andER (weakHead hPT)))) assumeHead)))))
  refine allI 0 (freshInCtx_nil _) (allI 1 (freshInCtx_nil _) (allI 2 (freshInCtx_nil _) ?_))
  have h01 := allE_self 1 _ (allE_self 0 _ (ofDerives (Γ := []) hMain))
  have h2 := allE 700 (.var 2) (.imp (CmpO (.var 0) (.var 1) (.var 700)) (CmpProps (.var 0) (.var 1) (.var 700)))
    (safe_of_boundIn_below (allBoundIn_imp (hornDerivable_boundIn cmpBody_valid _) (cmpProps_boundIn _ _ _)) (termBelow_var (by omega))) h01
  simp only [Form.subst, cmpO_subst (x := 700) (Or.inl (by omega)), cmpProps_subst (x := 700) (Or.inl (by omega)),
    Term.subst, ↓reduceIte, show (0 : Nat) ≠ 700 by omega, show (1 : Nat) ≠ 700 by omega] at h2
  exact h2

theorem cmpO_props {Γ : List Form} {a b r : Term}
    (ha : TermBelow 800 a) (hb : TermBelow 800 b) (hr : TermBelow 800 r)
    (h : Prov Γ (CmpO a b r)) : Prov Γ (CmpProps a b r) := by
  have hi := inst012 (Γ := Γ) cmpO_props_closed
    (allBoundIn_imp (hornDerivable_boundIn cmpBody_valid _) (cmpProps_boundIn _ _ _)) ha hb hr
  simp only [Form.subst, cmpO_subst (x := 0) (Or.inl (by omega)), cmpO_subst (x := 1) (Or.inl (by omega)),
    cmpO_subst (x := 2) (Or.inl (by omega)), cmpO_subst (x := 906) (Or.inr (by omega)),
    cmpO_subst (x := 907) (Or.inr (by omega)), cmpO_subst (x := 908) (Or.inr (by omega)),
    cmpProps_subst (x := 0) (Or.inl (by omega)), cmpProps_subst (x := 1) (Or.inl (by omega)),
    cmpProps_subst (x := 2) (Or.inl (by omega)), cmpProps_subst (x := 906) (Or.inr (by omega)),
    cmpProps_subst (x := 907) (Or.inr (by omega)), cmpProps_subst (x := 908) (Or.inr (by omega)),
    Term.subst, ↓reduceIte,
    show (1 : Nat) ≠ 0 by omega, show (2 : Nat) ≠ 0 by omega, show (2 : Nat) ≠ 1 by omega,
    show (906 : Nat) ≠ 1 by omega, show (906 : Nat) ≠ 2 by omega, show (907 : Nat) ≠ 2 by omega,
    show (907 : Nat) ≠ 906 by omega, show (908 : Nat) ≠ 906 by omega, show (908 : Nat) ≠ 907 by omega,
    term_subst_of_not_free a 907 _ (termBelow_not_mem ha (by omega)),
    term_subst_of_not_free a 908 _ (termBelow_not_mem ha (by omega)),
    term_subst_of_not_free b 908 _ (termBelow_not_mem hb (by omega))] at hi
  exact impE hi h

theorem cmpO_flip_lt {Γ : List Form} {a b : Term} (ha : TermBelow 800 a) (hb : TermBelow 800 b)
    (h : Prov Γ (LtO a b)) : Prov Γ (GtO b a) :=
  impE (andEL (cmpO_props ha hb (termBelow_zero 800) h)) (eqRefl .zero)
theorem cmpO_flip_gt {Γ : List Form} {a b : Term} (ha : TermBelow 800 a) (hb : TermBelow 800 b)
    (h : Prov Γ (GtO a b)) : Prov Γ (LtO b a) :=
  impE (andEL (andER (andER (cmpO_props ha hb (termBelow_succ (termBelow_succ (termBelow_zero 800))) h)))) (eqRefl _)
theorem cmpO_flip_eq {Γ : List Form} {a b : Term} (ha : TermBelow 800 a) (hb : TermBelow 800 b)
    (h : Prov Γ (EqO a b)) : Prov Γ (EqO b a) :=
  andER (impE (andEL (andER (cmpO_props ha hb (termBelow_succ (termBelow_zero 800)) h))) (eqRefl _))
theorem cmpO_eq_imp_eq {Γ : List Form} {a b : Term} (ha : TermBelow 800 a) (hb : TermBelow 800 b)
    (h : Prov Γ (EqO a b)) : Prov Γ (.eq a b) :=
  andEL (impE (andEL (andER (cmpO_props ha hb (termBelow_succ (termBelow_zero 800)) h))) (eqRefl _))
theorem cmpO_res_cases {Γ : List Form} {a b r : Term}
    (ha : TermBelow 800 a) (hb : TermBelow 800 b) (hr : TermBelow 800 r)
    (h : Prov Γ (CmpO a b r)) :
    Prov Γ (.or (.eq r .zero) (.or (.eq r (.succ .zero)) (.eq r (.succ (.succ .zero))))) :=
  andER (andER (andER (cmpO_props ha hb hr h)))

/-- Totality of `CmpO` on `IsRawE0`. -/
theorem cmpO_total_closed :
    Derives (.all 0 (.all 1 (.imp (IsRawE0 (.var 0)) (.imp (IsRawE0 (.var 1))
      (.or (LtO (.var 0) (.var 1)) (.or (EqO (.var 0) (.var 1)) (GtO (.var 0) (.var 1)))))))) := by
  let G := Form.or (LtO (.var 0) (.var 1)) (.or (EqO (.var 0) (.var 1)) (GtO (.var 0) (.var 1)))
  let F := Form.imp (IsRawE0 (.var 0)) (.imp (IsRawE0 (.var 1)) G)
  have hBF : ValidIndBound F := validIndBound_of_boundIn
    (allBoundIn_imp (hornDerivable_boundIn rawE0Body_valid _)
      (allBoundIn_imp (hornDerivable_boundIn rawE0Body_valid _)
        (allBoundIn_or (hornDerivable_boundIn cmpBody_valid _)
          (allBoundIn_or (hornDerivable_boundIn cmpBody_valid _) (hornDerivable_boundIn cmpBody_valid _)))))
  have hG2 : AllFreeBelow 2 G :=
    allFreeBelow_or (allFreeBelow_horn cmpBody_valid (termBelow_pair3T (termBelow_var (by omega)) (termBelow_var (by omega)) (termBelow_zero 2)))
      (allFreeBelow_or (allFreeBelow_horn cmpBody_valid (termBelow_pair3T (termBelow_var (by omega)) (termBelow_var (by omega)) (termBelow_succ (termBelow_zero 2))))
        (allFreeBelow_horn cmpBody_valid (termBelow_pair3T (termBelow_var (by omega)) (termBelow_var (by omega)) (termBelow_succ (termBelow_succ (termBelow_zero 2))))))
  have hFF : AllFreeBelow 2 F :=
    allFreeBelow_imp (allFreeBelow_horn rawE0Body_valid (termBelow_var (by omega)))
      (allFreeBelow_imp (allFreeBelow_horn rawE0Body_valid (termBelow_var (by omega))) hG2)
  refine strongIndSum2 hBF hFF (impI (impI ?_))
  have hIHLow := allFreeBelow_IH2 hFF
  have hCtx2 : ∀ f ∈ [IsRawE0 (.var 1), IsRawE0 (.var 0),
      .all 790 (.all 791 (.imp (.lt (.add (.var 790) (.var 791)) (.add (.var 0) (.var 1)))
        ((F.subst 0 (.var 790)).subst 1 (.var 791))))], AllFreeBelow 2 f := by
    intro f hf; rcases List.mem_cons.mp hf with rfl | h1
    · exact allFreeBelow_horn rawE0Body_valid (termBelow_var (by omega))
    · rcases List.mem_cons.mp h1 with rfl | h2
      · exact allFreeBelow_horn rawE0Body_valid (termBelow_var (by omega))
      · have he := List.mem_singleton.mp h2; subst he; exact hIHLow
  refine isRawE0_cases 10 11 (termBelow_var (by omega)) (by omega) (by omega) (by omega)
    (fun y hy => freshInCtx_of_below (N := 2) hCtx2 (by omega)) (allFreeBelow_mono (by omega) hG2)
    (freshInCtx_of_below (N := 2) hCtx2 (by omega)) (freshInCtx_of_below (N := 2) hCtx2 (by omega))
    (allFreeBelow_not_mem (N := 2) hG2 (by omega)) (allFreeBelow_not_mem (N := 2) hG2 (by omega))
    (by simp [Term.vars]) (by simp [Term.vars]) (weakHead assumeHead) ?_ ?_
  · -- Case 0 = 0
    have hCtx10 : ∀ f ∈ [Form.eq (.var 0) zeroO, IsRawE0 (.var 1), IsRawE0 (.var 0),
        .all 790 (.all 791 (.imp (.lt (.add (.var 790) (.var 791)) (.add (.var 0) (.var 1)))
          ((F.subst 0 (.var 790)).subst 1 (.var 791))))], AllFreeBelow 2 f := by
      intro f hf; rcases List.mem_cons.mp hf with rfl | h'
      · exact allFreeBelow_eq (termBelow_var (by omega)) (termBelow_zero 2)
      · exact hCtx2 f h'
    refine isRawE0_cases 12 13 (termBelow_var (by omega)) (by omega) (by omega) (by omega)
      (fun y hy => freshInCtx_of_below (N := 2) hCtx10 (by omega)) (allFreeBelow_mono (by omega) hG2)
      (freshInCtx_of_below (N := 2) hCtx10 (by omega)) (freshInCtx_of_below (N := 2) hCtx10 (by omega))
      (allFreeBelow_not_mem (N := 2) hG2 (by omega)) (allFreeBelow_not_mem (N := 2) hG2 (by omega))
      (by simp [Term.vars]) (by simp [Term.vars]) (weakHead assumeHead) ?_ ?_
    · exact orIR (orIL (cmpO_congr (termBelow_zeroO 800) (termBelow_zeroO 800) (termBelow_succ (termBelow_zero 800))
        (termBelow_var (by omega)) (termBelow_var (by omega)) (termBelow_succ (termBelow_zero 800))
        (eqSymm (weakHead assumeHead)) (eqSymm assumeHead) (eqRefl _) cmpO_zero_zero))
    · exact orIL (cmpO_congr (termBelow_zeroO 800) (termBelow_consO (termBelow_var (by omega)) (termBelow_var (by omega))) (termBelow_zero 800)
        (termBelow_var (by omega)) (termBelow_var (by omega)) (termBelow_zero 800)
        (eqSymm (weakHead assumeHead)) (eqSymm (andEL assumeHead)) (eqRefl _)
        (cmpO_zero_cons (termBelow_var (by omega)) (termBelow_var (by omega))))
  · -- Case 0 = consO 10 11
    have hCtx12 : ∀ f ∈ [Form.and (.eq (.var 0) (consO (.var 10) (.var 11))) (.and (IsRawE0 (.var 10)) (IsRawE0 (.var 11))),
        IsRawE0 (.var 1), IsRawE0 (.var 0),
        .all 790 (.all 791 (.imp (.lt (.add (.var 790) (.var 791)) (.add (.var 0) (.var 1)))
          ((F.subst 0 (.var 790)).subst 1 (.var 791))))], AllFreeBelow 12 f := by
      intro f hf; rcases List.mem_cons.mp hf with rfl | h'
      · exact allFreeBelow_and (allFreeBelow_eq (termBelow_var (by omega)) (termBelow_consO (termBelow_var (by omega)) (termBelow_var (by omega))))
          (allFreeBelow_and (allFreeBelow_horn rawE0Body_valid (termBelow_var (by omega))) (allFreeBelow_horn rawE0Body_valid (termBelow_var (by omega))))
      · exact allFreeBelow_mono (by omega) (hCtx2 f h')
    refine isRawE0_cases 12 13 (termBelow_var (by omega)) (by omega) (by omega) (by omega)
      (fun y hy => freshInCtx_of_below (N := 12) hCtx12 (by omega)) (allFreeBelow_mono (by omega) hG2)
      (freshInCtx_of_below (N := 12) hCtx12 (by omega)) (freshInCtx_of_below (N := 12) hCtx12 (by omega))
      (allFreeBelow_not_mem (N := 2) hG2 (by omega)) (allFreeBelow_not_mem (N := 2) hG2 (by omega))
      (by simp [Term.vars]) (by simp [Term.vars]) (weakHead assumeHead) ?_ ?_
    · exact orIR (orIR (cmpO_congr (termBelow_consO (termBelow_var (by omega)) (termBelow_var (by omega))) (termBelow_zeroO 800)
        (termBelow_succ (termBelow_succ (termBelow_zero 800)))
        (termBelow_var (by omega)) (termBelow_var (by omega)) (termBelow_succ (termBelow_succ (termBelow_zero 800)))
        (eqSymm (andEL (weakHead assumeHead))) (eqSymm assumeHead) (eqRefl _)
        (cmpO_cons_zero (termBelow_var (by omega)) (termBelow_var (by omega)))))
    · haveP hLtE := ltRwR (.add (.var 10) (.var 12))
        (congrAdd (eqSymm (andEL (weakHead assumeHead))) (eqSymm (andEL assumeHead)))
        (addLtAdd (consO_head_lt (.var 10) (.var 11)) (consO_head_lt (.var 12) (.var 13)))
      haveP hLtT := ltRwR (.add (.var 11) (.var 13))
        (congrAdd (eqSymm (andEL (weakHead assumeHead))) (eqSymm (andEL assumeHead)))
        (addLtAdd (consO_tail_lt (.var 10) (.var 11)) (consO_tail_lt (.var 12) (.var 13)))
      haveP hIHE := useIH2 hBF (weakHead (weakHead (weakHead (weakHead assumeHead))))
        (termBelow_var (by omega)) (termBelow_var (by omega)) hLtE
      simp only [F, G, Form.subst, form_subst_or,
        isRawE0_subst (x := 0) (Or.inl (by omega)), isRawE0_subst (x := 1) (Or.inl (by omega)),
        isRawE0_subst (x := 790) (Or.inl (by omega)), isRawE0_subst (x := 791) (Or.inl (by omega)),
        cmpO_subst (x := 0) (Or.inl (by omega)), cmpO_subst (x := 1) (Or.inl (by omega)),
        cmpO_subst (x := 790) (Or.inl (by omega)), cmpO_subst (x := 791) (Or.inl (by omega)),
        Term.subst, ↓reduceIte,
        show (1 : Nat) ≠ 0 by omega, show (790 : Nat) ≠ 1 by omega, show (791 : Nat) ≠ 790 by omega, show (10 : Nat) ≠ 791 by omega] at hIHE
      haveP hIHT := useIH2 hBF (weakHead (weakHead (weakHead (weakHead assumeHead))))
        (termBelow_var (by omega)) (termBelow_var (by omega)) hLtT
      simp only [F, G, Form.subst, form_subst_or,
        isRawE0_subst (x := 0) (Or.inl (by omega)), isRawE0_subst (x := 1) (Or.inl (by omega)),
        isRawE0_subst (x := 790) (Or.inl (by omega)), isRawE0_subst (x := 791) (Or.inl (by omega)),
        cmpO_subst (x := 0) (Or.inl (by omega)), cmpO_subst (x := 1) (Or.inl (by omega)),
        cmpO_subst (x := 790) (Or.inl (by omega)), cmpO_subst (x := 791) (Or.inl (by omega)),
        Term.subst, ↓reduceIte,
        show (1 : Nat) ≠ 0 by omega, show (790 : Nat) ≠ 1 by omega, show (791 : Nat) ≠ 790 by omega, show (11 : Nat) ≠ 791 by omega] at hIHT
      haveP hCmpE := impE (impE hIHE (andEL (andER (weakHead assumeHead)))) (andEL (andER assumeHead))
      haveP hCmpT := impE (impE hIHT (andER (andER (weakHead assumeHead)))) (andER (andER assumeHead))
      refine orE3 hCmpE ?_ ?_ ?_
      · exact orIL (cmpO_congr (termBelow_consO (termBelow_var (by omega)) (termBelow_var (by omega)))
          (termBelow_consO (termBelow_var (by omega)) (termBelow_var (by omega))) (termBelow_zero 800)
          (termBelow_var (by omega)) (termBelow_var (by omega)) (termBelow_zero 800)
          (eqSymm (andEL (weakHead (weakHead assumeHead)))) (eqSymm (andEL (weakHead assumeHead))) (eqRefl _)
          (cmpO_cons_cons (termBelow_var (by omega)) (termBelow_var (by omega))
            (termBelow_var (by omega)) (termBelow_var (by omega)) (termBelow_zero 800)
            (orIL (andI (eqRefl _) assumeHead))))
      · refine orE3 (weakHead hCmpT) ?_ ?_ ?_
        · exact orIL (cmpO_congr (termBelow_consO (termBelow_var (by omega)) (termBelow_var (by omega)))
            (termBelow_consO (termBelow_var (by omega)) (termBelow_var (by omega))) (termBelow_zero 800)
            (termBelow_var (by omega)) (termBelow_var (by omega)) (termBelow_zero 800)
            (eqSymm (andEL (weakHead (weakHead (weakHead assumeHead))))) (eqSymm (andEL (weakHead (weakHead assumeHead)))) (eqRefl _)
            (cmpO_cons_cons (termBelow_var (by omega)) (termBelow_var (by omega))
              (termBelow_var (by omega)) (termBelow_var (by omega)) (termBelow_zero 800)
              (orIR (orIR (andI (weakHead assumeHead) assumeHead)))))
        · exact orIR (orIL (cmpO_congr (termBelow_consO (termBelow_var (by omega)) (termBelow_var (by omega)))
            (termBelow_consO (termBelow_var (by omega)) (termBelow_var (by omega))) (termBelow_succ (termBelow_zero 800))
            (termBelow_var (by omega)) (termBelow_var (by omega)) (termBelow_succ (termBelow_zero 800))
            (eqSymm (andEL (weakHead (weakHead (weakHead assumeHead))))) (eqSymm (andEL (weakHead (weakHead assumeHead)))) (eqRefl _)
            (cmpO_cons_cons (termBelow_var (by omega)) (termBelow_var (by omega))
              (termBelow_var (by omega)) (termBelow_var (by omega)) (termBelow_succ (termBelow_zero 800))
              (orIR (orIR (andI (weakHead assumeHead) assumeHead))))))
        · exact orIR (orIR (cmpO_congr (termBelow_consO (termBelow_var (by omega)) (termBelow_var (by omega)))
            (termBelow_consO (termBelow_var (by omega)) (termBelow_var (by omega))) (termBelow_succ (termBelow_succ (termBelow_zero 800)))
            (termBelow_var (by omega)) (termBelow_var (by omega)) (termBelow_succ (termBelow_succ (termBelow_zero 800)))
            (eqSymm (andEL (weakHead (weakHead (weakHead assumeHead))))) (eqSymm (andEL (weakHead (weakHead assumeHead)))) (eqRefl _)
            (cmpO_cons_cons (termBelow_var (by omega)) (termBelow_var (by omega))
              (termBelow_var (by omega)) (termBelow_var (by omega)) (termBelow_succ (termBelow_succ (termBelow_zero 800)))
              (orIR (orIR (andI (weakHead assumeHead) assumeHead))))))
      · exact orIR (orIR (cmpO_congr (termBelow_consO (termBelow_var (by omega)) (termBelow_var (by omega)))
          (termBelow_consO (termBelow_var (by omega)) (termBelow_var (by omega))) (termBelow_succ (termBelow_succ (termBelow_zero 800)))
          (termBelow_var (by omega)) (termBelow_var (by omega)) (termBelow_succ (termBelow_succ (termBelow_zero 800)))
          (eqSymm (andEL (weakHead (weakHead assumeHead)))) (eqSymm (andEL (weakHead assumeHead))) (eqRefl _)
          (cmpO_cons_cons (termBelow_var (by omega)) (termBelow_var (by omega))
            (termBelow_var (by omega)) (termBelow_var (by omega)) (termBelow_succ (termBelow_succ (termBelow_zero 800)))
            (orIR (orIL (andI (eqRefl _) assumeHead))))))

theorem cmpO_total {Γ : List Form} {a b : Term} (ha : TermBelow 800 a) (hb : TermBelow 800 b)
    (h1 : Prov Γ (IsRawE0 a)) (h2 : Prov Γ (IsRawE0 b)) :
    Prov Γ (.or (LtO a b) (.or (EqO a b) (GtO a b))) := by
  have hi := inst01 (Γ := Γ) cmpO_total_closed
    (allBoundIn_imp (hornDerivable_boundIn rawE0Body_valid _)
      (allBoundIn_imp (hornDerivable_boundIn rawE0Body_valid _)
        (allBoundIn_or (hornDerivable_boundIn cmpBody_valid _)
          (allBoundIn_or (hornDerivable_boundIn cmpBody_valid _) (hornDerivable_boundIn cmpBody_valid _))))) ha hb
  simp only [Form.subst, form_subst_or,
    isRawE0_subst (x := 0) (Or.inl (by omega)), isRawE0_subst (x := 1) (Or.inl (by omega)),
    isRawE0_subst (x := 906) (Or.inr (by omega)), isRawE0_subst (x := 907) (Or.inr (by omega)),
    cmpO_subst (x := 0) (Or.inl (by omega)), cmpO_subst (x := 1) (Or.inl (by omega)),
    cmpO_subst (x := 906) (Or.inr (by omega)), cmpO_subst (x := 907) (Or.inr (by omega)),
    Term.subst, ↓reduceIte,
    show (1 : Nat) ≠ 0 by omega, show (906 : Nat) ≠ 1 by omega, show (907 : Nat) ≠ 906 by omega,
    term_subst_of_not_free a 907 _ (termBelow_not_mem ha (by omega))] at hi
  exact impE (impE hi h1) h2

/-- Functional uniqueness of `CmpO`. -/
theorem cmpO_unique_closed :
    Derives (.all 0 (.all 1 (.all 2 (.all 3 (.imp (CmpO (.var 0) (.var 1) (.var 2))
      (.imp (CmpO (.var 0) (.var 1) (.var 3)) (.eq (.var 2) (.var 3)))))))) := by
  let F := Form.all 700 (.all 701 (.imp (CmpO (.var 0) (.var 1) (.var 700))
    (.imp (CmpO (.var 0) (.var 1) (.var 701)) (.eq (.var 700) (.var 701)))))
  have hBF : ValidIndBound F := validIndBound_all ⟨by omega, by omega⟩ (validIndBound_all ⟨by omega, by omega⟩
    (validIndBound_of_boundIn (allBoundIn_imp (hornDerivable_boundIn cmpBody_valid _)
      (allBoundIn_imp (hornDerivable_boundIn cmpBody_valid _) (allBoundIn_eq _ _ _ _)))))
  have hFF : AllFreeBelow 2 F := allFreeBelow_all fun z hz => by
    simp only [Form.freeVars, List.mem_filter, List.mem_append, bne_iff_ne, ne_eq] at hz
    rcases hz with ⟨h1 | (h2 | h3), hne701⟩
    · have := (pair3T_vars _ _ _ z).mp (hornDerivable_freeVars cmpBody_valid _ z h1)
      simp only [Term.vars, List.mem_singleton] at this; omega
    · have := (pair3T_vars _ _ _ z).mp (hornDerivable_freeVars cmpBody_valid _ z h2)
      simp only [Term.vars, List.mem_singleton] at this; omega
    · simp only [Term.vars, List.mem_singleton] at h3; rcases h3 with rfl | rfl; exact Or.inl rfl; exact absurd rfl hne701
  have hMain : Derives (.all 0 (.all 1 F)) := by
    refine strongIndSum2 hBF hFF ?_
    have hIHLow := allFreeBelow_IH2 hFF
    refine allI 700 (freshInCtx_cons (allFreeBelow_not_mem (N := 2) hIHLow (by omega)) (freshInCtx_nil _))
      (allI 701 (freshInCtx_cons (allFreeBelow_not_mem (N := 2) hIHLow (by omega)) (freshInCtx_nil _)) (impI (impI ?_)))
    have hCtxU : ∀ f ∈ [CmpO (.var 0) (.var 1) (.var 701), CmpO (.var 0) (.var 1) (.var 700),
        .all 790 (.all 791 (.imp (.lt (.add (.var 790) (.var 791)) (.add (.var 0) (.var 1)))
          ((F.subst 0 (.var 790)).subst 1 (.var 791))))],
        ∀ v, (2 ≤ v ∧ v < 700) ∨ 800 ≤ v → v ∉ f.freeVars := by
      intro f hf v hv
      rcases List.mem_cons.mp hf with rfl | h1
      · exact hornDerivable_not_free cmpBody_valid (by simp [pair3T_vars, Term.vars]; omega)
      · rcases List.mem_cons.mp h1 with rfl | h2
        · exact hornDerivable_not_free cmpBody_valid (by simp [pair3T_vars, Term.vars]; omega)
        · have he := List.mem_singleton.mp h2; subst he; exact allFreeBelow_not_mem (N := 2) hIHLow (by omega)
    have hQeq : ∀ v, (2 ≤ v ∧ v < 700) ∨ 800 ≤ v → v ∉ (Form.eq (.var 700) (.var 701)).freeVars := fun v hv => by
      simp [Form.freeVars, Term.vars]; omega
    have hQlow : AllFreeBelow 800 (.eq (.var 700) (.var 701)) :=
      allFreeBelow_eq (termBelow_var (by omega)) (termBelow_var (by omega))
    refine cmpO_cases 10 11 12 13 (termBelow_var (by omega)) (termBelow_var (by omega)) (termBelow_var (by omega))
      ⟨by omega, by omega, by omega, by omega⟩
      (fun y hy => fun f hf => hCtxU f hf y (Or.inr hy)) hQlow
      ⟨fun f hf => hCtxU f hf 10 (Or.inl (by omega)), fun f hf => hCtxU f hf 11 (Or.inl (by omega)),
       fun f hf => hCtxU f hf 12 (Or.inl (by omega)), fun f hf => hCtxU f hf 13 (Or.inl (by omega))⟩
      ⟨hQeq 10 (Or.inl (by omega)), hQeq 11 (Or.inl (by omega)), hQeq 12 (Or.inl (by omega)), hQeq 13 (Or.inl (by omega))⟩
      ⟨by simp [Term.vars], by simp [Term.vars], by simp [Term.vars], by simp [Term.vars]⟩
      ⟨by simp [Term.vars], by simp [Term.vars], by simp [Term.vars], by simp [Term.vars]⟩
      ⟨by simp [Term.vars], by simp [Term.vars], by simp [Term.vars], by simp [Term.vars]⟩
      (weakHead assumeHead) ?_ ?_ ?_ ?_
    · -- Case 1: 0 = 0 ∧ 1 = 0 ∧ 700 = 1
      refine cmpO_cases 20 21 22 23 (termBelow_var (by omega)) (termBelow_var (by omega)) (termBelow_var (by omega))
        ⟨by omega, by omega, by omega, by omega⟩
        (fun y hy => freshInCtx_cons (by simp [Form.and, Form.freeVars, Term.vars]; omega) (fun f hf => hCtxU f hf y (Or.inr hy))) hQlow
        ⟨freshInCtx_cons (by simp [Form.and, Form.freeVars, Term.vars]) (fun f hf => hCtxU f hf 20 (Or.inl (by omega))),
         freshInCtx_cons (by simp [Form.and, Form.freeVars, Term.vars]) (fun f hf => hCtxU f hf 21 (Or.inl (by omega))),
         freshInCtx_cons (by simp [Form.and, Form.freeVars, Term.vars]) (fun f hf => hCtxU f hf 22 (Or.inl (by omega))),
         freshInCtx_cons (by simp [Form.and, Form.freeVars, Term.vars]) (fun f hf => hCtxU f hf 23 (Or.inl (by omega)))⟩
        ⟨hQeq 20 (Or.inl (by omega)), hQeq 21 (Or.inl (by omega)), hQeq 22 (Or.inl (by omega)), hQeq 23 (Or.inl (by omega))⟩
        ⟨by simp [Term.vars], by simp [Term.vars], by simp [Term.vars], by simp [Term.vars]⟩
        ⟨by simp [Term.vars], by simp [Term.vars], by simp [Term.vars], by simp [Term.vars]⟩
        ⟨by simp [Term.vars], by simp [Term.vars], by simp [Term.vars], by simp [Term.vars]⟩
        (weakHead assumeHead) ?_ ?_ ?_ ?_
      · exact eqTrans (andER (weakHead assumeHead)) (eqSymm (andER assumeHead))
      · exact botE (negE (consO_ne_zero (.var 20) (.var 21)) (eqTrans (eqSymm (andEL (andER assumeHead))) (andER (andEL (weakHead assumeHead)))))
      · exact botE (negE (consO_ne_zero (.var 20) (.var 21)) (eqTrans (eqSymm (andEL assumeHead)) (andEL (andEL (weakHead assumeHead)))))
      · exact botE (negE (consO_ne_zero (.var 20) (.var 21)) (eqTrans (eqSymm (andEL assumeHead)) (andEL (andEL (weakHead assumeHead)))))
    · -- Case 2: 0 = 0 ∧ 1 = consO 10 11 ∧ 700 = 0
      refine cmpO_cases 20 21 22 23 (termBelow_var (by omega)) (termBelow_var (by omega)) (termBelow_var (by omega))
        ⟨by omega, by omega, by omega, by omega⟩
        (fun y hy => freshInCtx_cons (by simp [Form.and, Form.freeVars, consO_vars, Term.vars]; omega) (fun f hf => hCtxU f hf y (Or.inr hy))) hQlow
        ⟨freshInCtx_cons (by simp [Form.and, Form.freeVars, consO_vars, Term.vars]) (fun f hf => hCtxU f hf 20 (Or.inl (by omega))),
         freshInCtx_cons (by simp [Form.and, Form.freeVars, consO_vars, Term.vars]) (fun f hf => hCtxU f hf 21 (Or.inl (by omega))),
         freshInCtx_cons (by simp [Form.and, Form.freeVars, consO_vars, Term.vars]) (fun f hf => hCtxU f hf 22 (Or.inl (by omega))),
         freshInCtx_cons (by simp [Form.and, Form.freeVars, consO_vars, Term.vars]) (fun f hf => hCtxU f hf 23 (Or.inl (by omega)))⟩
        ⟨hQeq 20 (Or.inl (by omega)), hQeq 21 (Or.inl (by omega)), hQeq 22 (Or.inl (by omega)), hQeq 23 (Or.inl (by omega))⟩
        ⟨by simp [Term.vars], by simp [Term.vars], by simp [Term.vars], by simp [Term.vars]⟩
        ⟨by simp [Term.vars], by simp [Term.vars], by simp [Term.vars], by simp [Term.vars]⟩
        ⟨by simp [Term.vars], by simp [Term.vars], by simp [Term.vars], by simp [Term.vars]⟩
        (weakHead assumeHead) ?_ ?_ ?_ ?_
      · exact botE (negE (consO_ne_zero (.var 10) (.var 11)) (eqTrans (eqSymm (andEL (andER (weakHead assumeHead)))) (andER (andEL assumeHead))))
      · exact eqTrans (andER (andER (weakHead assumeHead))) (eqSymm (andER (andER assumeHead)))
      · exact botE (negE (consO_ne_zero (.var 20) (.var 21)) (eqTrans (eqSymm (andEL assumeHead)) (andEL (weakHead assumeHead))))
      · exact botE (negE (consO_ne_zero (.var 20) (.var 21)) (eqTrans (eqSymm (andEL assumeHead)) (andEL (weakHead assumeHead))))
    · -- Case 3: 0 = consO 10 11 ∧ 1 = 0 ∧ 700 = 2
      refine cmpO_cases 20 21 22 23 (termBelow_var (by omega)) (termBelow_var (by omega)) (termBelow_var (by omega))
        ⟨by omega, by omega, by omega, by omega⟩
        (fun y hy => freshInCtx_cons (by simp [Form.and, Form.freeVars, consO_vars, Term.vars]; omega) (fun f hf => hCtxU f hf y (Or.inr hy))) hQlow
        ⟨freshInCtx_cons (by simp [Form.and, Form.freeVars, consO_vars, Term.vars]) (fun f hf => hCtxU f hf 20 (Or.inl (by omega))),
         freshInCtx_cons (by simp [Form.and, Form.freeVars, consO_vars, Term.vars]) (fun f hf => hCtxU f hf 21 (Or.inl (by omega))),
         freshInCtx_cons (by simp [Form.and, Form.freeVars, consO_vars, Term.vars]) (fun f hf => hCtxU f hf 22 (Or.inl (by omega))),
         freshInCtx_cons (by simp [Form.and, Form.freeVars, consO_vars, Term.vars]) (fun f hf => hCtxU f hf 23 (Or.inl (by omega)))⟩
        ⟨hQeq 20 (Or.inl (by omega)), hQeq 21 (Or.inl (by omega)), hQeq 22 (Or.inl (by omega)), hQeq 23 (Or.inl (by omega))⟩
        ⟨by simp [Term.vars], by simp [Term.vars], by simp [Term.vars], by simp [Term.vars]⟩
        ⟨by simp [Term.vars], by simp [Term.vars], by simp [Term.vars], by simp [Term.vars]⟩
        ⟨by simp [Term.vars], by simp [Term.vars], by simp [Term.vars], by simp [Term.vars]⟩
        (weakHead assumeHead) ?_ ?_ ?_ ?_
      · exact botE (negE (consO_ne_zero (.var 10) (.var 11)) (eqTrans (eqSymm (andEL (weakHead assumeHead))) (andEL (andEL assumeHead))))
      · exact botE (negE (consO_ne_zero (.var 10) (.var 11)) (eqTrans (eqSymm (andEL (weakHead assumeHead))) (andEL assumeHead)))
      · exact eqTrans (andER (andER (weakHead assumeHead))) (eqSymm (andER (andER assumeHead)))
      · exact botE (negE (consO_ne_zero (.var 22) (.var 23)) (eqTrans (eqSymm (andEL (andER assumeHead))) (andEL (andER (weakHead assumeHead)))))
    · -- Case 4: 0 = consO 10 11 ∧ 1 = consO 12 13
      have hC4NF : ∀ v, (20 ≤ v ∧ v < 700) ∨ 800 ≤ v →
          v ∉ (Form.and (.eq (.var 0) (consO (.var 10) (.var 11)))
                (.and (.eq (.var 1) (consO (.var 12) (.var 13)))
                  (.or (.and (.eq (.var 700) .zero) (LtO (.var 10) (.var 12)))
                  (.or (.and (.eq (.var 700) (.succ (.succ .zero))) (GtO (.var 10) (.var 12)))
                       (.and (EqO (.var 10) (.var 12)) (CmpO (.var 11) (.var 13) (.var 700))))))).freeVars := fun v hv =>
        not_mem_freeVars_and (by simp [Form.freeVars, consO_vars, Term.vars]; omega)
          (not_mem_freeVars_and (by simp [Form.freeVars, consO_vars, Term.vars]; omega)
            (not_mem_freeVars_or
              (not_mem_freeVars_and (by simp [Form.freeVars, Term.vars]; omega) (hornDerivable_not_free cmpBody_valid (by simp [pair3T_vars, Term.vars]; omega)))
              (not_mem_freeVars_or
                (not_mem_freeVars_and (by simp [Form.freeVars, Term.vars]; omega) (hornDerivable_not_free cmpBody_valid (by simp [pair3T_vars, Term.vars]; omega)))
                (not_mem_freeVars_and (hornDerivable_not_free cmpBody_valid (by simp [pair3T_vars, Term.vars]; omega))
                  (hornDerivable_not_free cmpBody_valid (by simp [pair3T_vars, Term.vars]; omega))))))
      refine cmpO_cases 20 21 22 23 (termBelow_var (by omega)) (termBelow_var (by omega)) (termBelow_var (by omega))
        ⟨by omega, by omega, by omega, by omega⟩
        (fun y hy => freshInCtx_cons (hC4NF y (Or.inr hy)) (fun f hf => hCtxU f hf y (Or.inr hy))) hQlow
        ⟨freshInCtx_cons (hC4NF 20 (Or.inl (by omega))) (fun f hf => hCtxU f hf 20 (Or.inl (by omega))),
         freshInCtx_cons (hC4NF 21 (Or.inl (by omega))) (fun f hf => hCtxU f hf 21 (Or.inl (by omega))),
         freshInCtx_cons (hC4NF 22 (Or.inl (by omega))) (fun f hf => hCtxU f hf 22 (Or.inl (by omega))),
         freshInCtx_cons (hC4NF 23 (Or.inl (by omega))) (fun f hf => hCtxU f hf 23 (Or.inl (by omega)))⟩
        ⟨hQeq 20 (Or.inl (by omega)), hQeq 21 (Or.inl (by omega)), hQeq 22 (Or.inl (by omega)), hQeq 23 (Or.inl (by omega))⟩
        ⟨by simp [Term.vars], by simp [Term.vars], by simp [Term.vars], by simp [Term.vars]⟩
        ⟨by simp [Term.vars], by simp [Term.vars], by simp [Term.vars], by simp [Term.vars]⟩
        ⟨by simp [Term.vars], by simp [Term.vars], by simp [Term.vars], by simp [Term.vars]⟩
        (weakHead assumeHead) ?_ ?_ ?_ ?_
      · exact botE (negE (consO_ne_zero (.var 10) (.var 11)) (eqTrans (eqSymm (andEL (weakHead assumeHead))) (andEL (andEL assumeHead))))
      · exact botE (negE (consO_ne_zero (.var 10) (.var 11)) (eqTrans (eqSymm (andEL (weakHead assumeHead))) (andEL assumeHead)))
      · exact botE (negE (consO_ne_zero (.var 12) (.var 13)) (eqTrans (eqSymm (andEL (andER (weakHead assumeHead)))) (andEL (andER assumeHead))))
      · haveP hEqA := consO_inj (eqTrans (eqSymm (andEL assumeHead)) (andEL (weakHead assumeHead)))
        haveP hEqB := consO_inj (eqTrans (eqSymm (andEL (andER assumeHead))) (andEL (andER (weakHead assumeHead))))
        haveP hLtE := ltRwR (.add (.var 10) (.var 12))
          (congrAdd (eqSymm (andEL (weakHead assumeHead))) (eqSymm (andEL (andER (weakHead assumeHead)))))
          (addLtAdd (consO_head_lt (.var 10) (.var 11)) (consO_head_lt (.var 12) (.var 13)))
        haveP hLtT := ltRwR (.add (.var 11) (.var 13))
          (congrAdd (eqSymm (andEL (weakHead assumeHead))) (eqSymm (andEL (andER (weakHead assumeHead)))))
          (addLtAdd (consO_tail_lt (.var 10) (.var 11)) (consO_tail_lt (.var 12) (.var 13)))
        haveP hIHE := useIH2 hBF (weakHead (weakHead (weakHead (weakHead assumeHead))))
          (termBelow_var (by omega)) (termBelow_var (by omega)) hLtE
        simp only [F, Form.subst, cmpO_subst (x := 0) (Or.inl (by omega)), cmpO_subst (x := 1) (Or.inl (by omega)),
          cmpO_subst (x := 790) (Or.inl (by omega)), cmpO_subst (x := 791) (Or.inl (by omega)),
          Term.subst, ↓reduceIte,
          show (700 : Nat) ≠ 0 by omega, show (700 : Nat) ≠ 1 by omega, show (700 : Nat) ≠ 790 by omega, show (700 : Nat) ≠ 791 by omega,
          show (701 : Nat) ≠ 0 by omega, show (701 : Nat) ≠ 1 by omega, show (701 : Nat) ≠ 790 by omega, show (701 : Nat) ≠ 791 by omega,
          show (1 : Nat) ≠ 0 by omega, show (790 : Nat) ≠ 1 by omega, show (791 : Nat) ≠ 790 by omega, show (10 : Nat) ≠ 791 by omega] at hIHE
        haveP hIHT := useIH2 hBF (weakHead (weakHead (weakHead (weakHead assumeHead))))
          (termBelow_var (by omega)) (termBelow_var (by omega)) hLtT
        simp only [F, Form.subst, cmpO_subst (x := 0) (Or.inl (by omega)), cmpO_subst (x := 1) (Or.inl (by omega)),
          cmpO_subst (x := 790) (Or.inl (by omega)), cmpO_subst (x := 791) (Or.inl (by omega)),
          Term.subst, ↓reduceIte,
          show (700 : Nat) ≠ 0 by omega, show (700 : Nat) ≠ 1 by omega, show (700 : Nat) ≠ 790 by omega, show (700 : Nat) ≠ 791 by omega,
          show (701 : Nat) ≠ 0 by omega, show (701 : Nat) ≠ 1 by omega, show (701 : Nat) ≠ 790 by omega, show (701 : Nat) ≠ 791 by omega,
          show (1 : Nat) ≠ 0 by omega, show (790 : Nat) ≠ 1 by omega, show (791 : Nat) ≠ 790 by omega, show (11 : Nat) ≠ 791 by omega] at hIHT
        have hUseE : ∀ {Δ : List Form} {r1 r2 : Term}, TermBelow 700 r1 → TermBelow 700 r2 →
            Prov Δ (.all 700 (.all 701 (.imp (CmpO (.var 10) (.var 12) (.var 700))
              (.imp (CmpO (.var 10) (.var 12) (.var 701)) (.eq (.var 700) (.var 701)))))) →
            Prov Δ (CmpO (.var 10) (.var 12) r1) → Prov Δ (CmpO (.var 10) (.var 12) r2) → Prov Δ (.eq r1 r2) := by
          intro Δ r1 r2 hr1 hr2 hAll h1 h2
          have ha1 := allE 700 r1 _ (validIndBound_safe_below (validIndBound_all ⟨by omega, by omega⟩
            (validIndBound_of_boundIn (allBoundIn_imp (cmpO_boundIn _ _ _)
              (allBoundIn_imp (cmpO_boundIn _ _ _) (allBoundIn_eq _ _ _ _))))) hr1) hAll
          simp only [Form.subst, cmpO_subst (x := 700) (Or.inl (by omega)), Term.subst, ↓reduceIte,
            show (701 : Nat) ≠ 700 by omega, show (10 : Nat) ≠ 700 by omega, show (12 : Nat) ≠ 700 by omega] at ha1
          have ha2 := allE 701 r2 _ (safe_of_boundIn_below (allBoundIn_imp (cmpO_boundIn _ _ _)
            (allBoundIn_imp (cmpO_boundIn _ _ _) (allBoundIn_eq _ _ _ _))) (termBelow_mono (by omega) hr2)) ha1
          simp only [Form.subst, cmpO_subst (x := 701) (Or.inl (by omega)), Term.subst, ↓reduceIte,
            show (10 : Nat) ≠ 701 by omega, show (12 : Nat) ≠ 701 by omega,
            term_subst_of_not_free r1 701 r2 (termBelow_not_mem (N := 700) hr1 (by omega))] at ha2
          exact impE (impE ha2 h1) h2
        -- Rewrite second branch from (20,21,22,23) to (10,11,12,13)
        refine orE3 (andER (andER (weakHead assumeHead))) ?_ ?_ ?_
        · refine orE3 (andER (andER (weakHead assumeHead))) ?_ ?_ ?_
          · exact eqTrans (andEL (weakHead assumeHead)) (eqSymm (andEL assumeHead))
          · haveP hGt := cmpO_congr (termBelow_var (by omega)) (termBelow_var (by omega)) (termBelow_succ (termBelow_succ (termBelow_zero 800)))
              (termBelow_var (by omega)) (termBelow_var (by omega)) (termBelow_succ (termBelow_succ (termBelow_zero 800)))
              (andEL (weakHead (weakHead hEqA))) (andEL (weakHead (weakHead hEqB))) (eqRefl _) (andER assumeHead)
            exact botE (negE zero_ne_two (hUseE (termBelow_zero 700) (termBelow_succ (termBelow_succ (termBelow_zero 700)))
              (weakHead (weakHead hIHE)) (andER (weakHead assumeHead)) hGt))
          · haveP hEq := cmpO_congr (termBelow_var (by omega)) (termBelow_var (by omega)) (termBelow_succ (termBelow_zero 800))
              (termBelow_var (by omega)) (termBelow_var (by omega)) (termBelow_succ (termBelow_zero 800))
              (andEL (weakHead (weakHead hEqA))) (andEL (weakHead (weakHead hEqB))) (eqRefl _) (andEL assumeHead)
            exact botE (negE zero_ne_one (hUseE (termBelow_zero 700) (termBelow_succ (termBelow_zero 700))
              (weakHead (weakHead hIHE)) (andER (weakHead assumeHead)) hEq))
        · refine orE3 (andER (andER (weakHead assumeHead))) ?_ ?_ ?_
          · haveP hLt := cmpO_congr (termBelow_var (by omega)) (termBelow_var (by omega)) (termBelow_zero 800)
              (termBelow_var (by omega)) (termBelow_var (by omega)) (termBelow_zero 800)
              (andEL (weakHead (weakHead hEqA))) (andEL (weakHead (weakHead hEqB))) (eqRefl _) (andER assumeHead)
            exact botE (negE zero_ne_two (eqSymm (hUseE (termBelow_succ (termBelow_succ (termBelow_zero 700))) (termBelow_zero 700)
              (weakHead (weakHead hIHE)) (andER (weakHead assumeHead)) hLt)))
          · exact eqTrans (andEL (weakHead assumeHead)) (eqSymm (andEL assumeHead))
          · haveP hEq := cmpO_congr (termBelow_var (by omega)) (termBelow_var (by omega)) (termBelow_succ (termBelow_zero 800))
              (termBelow_var (by omega)) (termBelow_var (by omega)) (termBelow_succ (termBelow_zero 800))
              (andEL (weakHead (weakHead hEqA))) (andEL (weakHead (weakHead hEqB))) (eqRefl _) (andEL assumeHead)
            exact botE (negE one_ne_two (eqSymm (hUseE (termBelow_succ (termBelow_succ (termBelow_zero 700))) (termBelow_succ (termBelow_zero 700))
              (weakHead (weakHead hIHE)) (andER (weakHead assumeHead)) hEq)))
        · refine orE3 (andER (andER (weakHead assumeHead))) ?_ ?_ ?_
          · haveP hLt := cmpO_congr (termBelow_var (by omega)) (termBelow_var (by omega)) (termBelow_zero 800)
              (termBelow_var (by omega)) (termBelow_var (by omega)) (termBelow_zero 800)
              (andEL (weakHead (weakHead hEqA))) (andEL (weakHead (weakHead hEqB))) (eqRefl _) (andER assumeHead)
            exact botE (negE zero_ne_one (eqSymm (hUseE (termBelow_succ (termBelow_zero 700)) (termBelow_zero 700)
              (weakHead (weakHead hIHE)) (andEL (weakHead assumeHead)) hLt)))
          · haveP hGt := cmpO_congr (termBelow_var (by omega)) (termBelow_var (by omega)) (termBelow_succ (termBelow_succ (termBelow_zero 800)))
              (termBelow_var (by omega)) (termBelow_var (by omega)) (termBelow_succ (termBelow_succ (termBelow_zero 800)))
              (andEL (weakHead (weakHead hEqA))) (andEL (weakHead (weakHead hEqB))) (eqRefl _) (andER assumeHead)
            exact botE (negE one_ne_two (hUseE (termBelow_succ (termBelow_zero 700)) (termBelow_succ (termBelow_succ (termBelow_zero 700)))
              (weakHead (weakHead hIHE)) (andEL (weakHead assumeHead)) hGt))
          · haveP hC2 := cmpO_congr (termBelow_var (by omega)) (termBelow_var (by omega)) (termBelow_var (by omega))
              (termBelow_var (by omega)) (termBelow_var (by omega)) (termBelow_var (by omega))
              (andER (weakHead (weakHead hEqA))) (andER (weakHead (weakHead hEqB))) (eqRefl _) (andER assumeHead)
            haveP hTU := allE_self 701 _ (allE_self 700 _ (weakHead (weakHead hIHT)))
            exact impE (impE hTU (andER (weakHead assumeHead))) hC2
  refine allI 0 (freshInCtx_nil _) (allI 1 (freshInCtx_nil _) (allI 2 (freshInCtx_nil _) (allI 3 (freshInCtx_nil _) ?_)))
  have h01 := allE_self 1 _ (allE_self 0 _ (ofDerives (Γ := []) hMain))
  have h2 := allE 700 (.var 2) _ (validIndBound_safe_below (validIndBound_all ⟨by omega, by omega⟩
    (validIndBound_of_boundIn (allBoundIn_imp (cmpO_boundIn _ _ _)
      (allBoundIn_imp (cmpO_boundIn _ _ _) (allBoundIn_eq _ _ _ _))))) (termBelow_var (by omega))) h01
  simp only [Form.subst, cmpO_subst (x := 700) (Or.inl (by omega)), Term.subst, ↓reduceIte,
    show (701 : Nat) ≠ 700 by omega, show (0 : Nat) ≠ 700 by omega, show (1 : Nat) ≠ 700 by omega] at h2
  have h3 := allE 701 (.var 3) _ (safe_of_boundIn_below (allBoundIn_imp (cmpO_boundIn _ _ _)
    (allBoundIn_imp (cmpO_boundIn _ _ _) (allBoundIn_eq _ _ _ _))) (termBelow_var (by omega))) h2
  simp only [Form.subst, cmpO_subst (x := 701) (Or.inl (by omega)), Term.subst, ↓reduceIte,
    show (0 : Nat) ≠ 701 by omega, show (1 : Nat) ≠ 701 by omega, show (2 : Nat) ≠ 701 by omega] at h3
  exact h3

theorem cmpO_unique {Γ : List Form} {a b r1 r2 : Term}
    (ha : TermBelow 800 a) (hb : TermBelow 800 b) (hr1 : TermBelow 800 r1) (hr2 : TermBelow 800 r2)
    (h1 : Prov Γ (CmpO a b r1)) (h2 : Prov Γ (CmpO a b r2)) : Prov Γ (.eq r1 r2) := by
  have hi := inst0123 (Γ := Γ) cmpO_unique_closed
    (allBoundIn_imp (hornDerivable_boundIn cmpBody_valid _)
      (allBoundIn_imp (hornDerivable_boundIn cmpBody_valid _) (allBoundIn_eq _ _ _ _))) ha hb hr1 hr2
  simp only [Form.subst, cmpO_subst (x := 0) (Or.inl (by omega)), cmpO_subst (x := 1) (Or.inl (by omega)),
    cmpO_subst (x := 2) (Or.inl (by omega)), cmpO_subst (x := 3) (Or.inl (by omega)),
    cmpO_subst (x := 906) (Or.inr (by omega)), cmpO_subst (x := 907) (Or.inr (by omega)),
    cmpO_subst (x := 908) (Or.inr (by omega)), cmpO_subst (x := 909) (Or.inr (by omega)),
    Term.subst, ↓reduceIte,
    show (1 : Nat) ≠ 0 by omega, show (2 : Nat) ≠ 0 by omega, show (3 : Nat) ≠ 0 by omega,
    show (2 : Nat) ≠ 1 by omega, show (3 : Nat) ≠ 1 by omega, show (3 : Nat) ≠ 2 by omega,
    show (906 : Nat) ≠ 1 by omega, show (906 : Nat) ≠ 2 by omega, show (906 : Nat) ≠ 3 by omega,
    show (907 : Nat) ≠ 2 by omega, show (907 : Nat) ≠ 3 by omega, show (908 : Nat) ≠ 3 by omega,
    show (907 : Nat) ≠ 906 by omega, show (908 : Nat) ≠ 906 by omega, show (909 : Nat) ≠ 906 by omega,
    show (908 : Nat) ≠ 907 by omega, show (909 : Nat) ≠ 907 by omega, show (909 : Nat) ≠ 908 by omega,
    term_subst_of_not_free a 907 _ (termBelow_not_mem ha (by omega)),
    term_subst_of_not_free a 908 _ (termBelow_not_mem ha (by omega)),
    term_subst_of_not_free a 909 _ (termBelow_not_mem ha (by omega)),
    term_subst_of_not_free b 908 _ (termBelow_not_mem hb (by omega)),
    term_subst_of_not_free b 909 _ (termBelow_not_mem hb (by omega)),
    term_subst_of_not_free r1 909 _ (termBelow_not_mem hr1 (by omega))] at hi
  exact impE (impE hi h1) h2

theorem ltO_asym {Γ : List Form} {a b : Term} (ha : TermBelow 800 a) (hb : TermBelow 800 b)
    (h : Prov Γ (LtO a b)) : Prov Γ (.neg (LtO b a)) :=
  negI (negE zero_ne_two (cmpO_unique hb ha (termBelow_zero 800) (termBelow_succ (termBelow_succ (termBelow_zero 800)))
    assumeHead (cmpO_flip_lt ha hb (weakHead h))))

theorem ltO_irrefl {Γ : List Form} {a : Term} (ha : TermBelow 800 a) : Prov Γ (.neg (LtO a a)) :=
  negI (negE (ltO_asym ha ha assumeHead) assumeHead)

theorem ltO_ne {Γ : List Form} {a b : Term} (ha : TermBelow 800 a) (hb : TermBelow 800 b)
    (h : Prov Γ (LtO a b)) : Prov Γ (.neg (.eq a b)) :=
  negI (negE (ltO_irrefl ha) (cmpO_congr ha hb (termBelow_zero 800) ha ha (termBelow_zero 800)
    (eqRefl a) (eqSymm assumeHead) (eqRefl .zero) (weakHead h)))

theorem ltO_trichotomy {Γ : List Form} {a b : Term} (ha : TermBelow 800 a) (hb : TermBelow 800 b)
    (h1 : Prov Γ (IsRawE0 a)) (h2 : Prov Γ (IsRawE0 b)) :
    Prov Γ (.or (LtO a b) (.or (.eq a b) (LtO b a))) :=
  orE3 (cmpO_total ha hb h1 h2)
    (orIL assumeHead)
    (orIR (orIL (cmpO_eq_imp_eq ha hb assumeHead)))
    (orIR (orIR (cmpO_flip_gt ha hb assumeHead)))

theorem ltO_zero_neg_closed : Derives (.all 0 (.neg (LtO (.var 0) zeroO))) := by
  refine allI 0 (freshInCtx_nil _) (negI ?_)
  refine cmpO_cases 10 11 12 13 (termBelow_var (by omega)) (termBelow_zeroO 800) (termBelow_zero 800)
    ⟨by omega, by omega, by omega, by omega⟩
    (fun y hy => freshInCtx_cons (allFreeBelow_not_mem (N := 800) (allFreeBelow_horn cmpBody_valid
      (termBelow_pair3T (termBelow_var (by omega)) (termBelow_zeroO 800) (termBelow_zero 800))) hy) (freshInCtx_nil _))
    (allFreeBelow_eq (termBelow_zero 800) (termBelow_succ (termBelow_zero 800)))
    ⟨freshInCtx_cons (hornDerivable_not_free cmpBody_valid (by simp [pair3T_vars, Term.vars])) (freshInCtx_nil _),
     freshInCtx_cons (hornDerivable_not_free cmpBody_valid (by simp [pair3T_vars, Term.vars])) (freshInCtx_nil _),
     freshInCtx_cons (hornDerivable_not_free cmpBody_valid (by simp [pair3T_vars, Term.vars])) (freshInCtx_nil _),
     freshInCtx_cons (hornDerivable_not_free cmpBody_valid (by simp [pair3T_vars, Term.vars])) (freshInCtx_nil _)⟩
    ⟨by simp [Form.bot, Form.freeVars, Term.vars], by simp [Form.bot, Form.freeVars, Term.vars],
     by simp [Form.bot, Form.freeVars, Term.vars], by simp [Form.bot, Form.freeVars, Term.vars]⟩
    ⟨by simp [Term.vars], by simp [Term.vars], by simp [Term.vars], by simp [Term.vars]⟩
    ⟨by simp [Term.vars], by simp [Term.vars], by simp [Term.vars], by simp [Term.vars]⟩
    ⟨by simp [Term.vars], by simp [Term.vars], by simp [Term.vars], by simp [Term.vars]⟩
    assumeHead
    (negE zero_ne_one (andER assumeHead))
    (negE (consO_ne_zero (.var 10) (.var 11)) (eqSymm (andEL (andER assumeHead))))
    (negE zero_ne_two (andER (andER assumeHead)))
    (negE (consO_ne_zero (.var 12) (.var 13)) (eqSymm (andEL (andER assumeHead))))

theorem ltO_zero_neg {Γ : List Form} {a : Term} (ha : TermBelow 800 a) :
    Prov Γ (.neg (LtO a zeroO)) := by
  have hi := inst0 (Γ := Γ) ltO_zero_neg_closed (allBoundIn_neg (hornDerivable_boundIn cmpBody_valid _)) ha
  simp only [Form.subst, cmpO_subst (x := 0) (Or.inl (by omega)), Term.subst, ↓reduceIte] at hi
  exact hi

theorem ltO_cons_elim_closed :
    Derives (.all 0 (.all 1 (.all 2 (.all 3 (.imp (LtO (consO (.var 0) (.var 1)) (consO (.var 2) (.var 3)))
      (.or (LtO (.var 0) (.var 2)) (.and (.eq (.var 0) (.var 2)) (LtO (.var 1) (.var 3))))))))) := by
  refine allI 0 (freshInCtx_nil _) (allI 1 (freshInCtx_nil _) (allI 2 (freshInCtx_nil _) (allI 3 (freshInCtx_nil _) (impI ?_))))
  have hQ4 : AllFreeBelow 4 (.or (LtO (.var 0) (.var 2)) (.and (.eq (.var 0) (.var 2)) (LtO (.var 1) (.var 3)))) :=
    allFreeBelow_or (allFreeBelow_horn cmpBody_valid (termBelow_pair3T (termBelow_var (by omega)) (termBelow_var (by omega)) (termBelow_zero 4)))
      (allFreeBelow_and (allFreeBelow_eq (termBelow_var (by omega)) (termBelow_var (by omega)))
        (allFreeBelow_horn cmpBody_valid (termBelow_pair3T (termBelow_var (by omega)) (termBelow_var (by omega)) (termBelow_zero 4))))
  have hH4 : AllFreeBelow 4 (LtO (consO (.var 0) (.var 1)) (consO (.var 2) (.var 3))) :=
    allFreeBelow_horn cmpBody_valid (termBelow_pair3T (termBelow_consO (termBelow_var (by omega)) (termBelow_var (by omega)))
      (termBelow_consO (termBelow_var (by omega)) (termBelow_var (by omega))) (termBelow_zero 4))
  refine cmpO_cases 10 11 12 13
    (termBelow_consO (termBelow_var (by omega)) (termBelow_var (by omega)))
    (termBelow_consO (termBelow_var (by omega)) (termBelow_var (by omega))) (termBelow_zero 800)
    ⟨by omega, by omega, by omega, by omega⟩
    (fun y hy => freshInCtx_cons (allFreeBelow_not_mem (N := 4) hH4 (by omega)) (freshInCtx_nil _))
    (allFreeBelow_mono (by omega) hQ4)
    ⟨freshInCtx_cons (allFreeBelow_not_mem (N := 4) hH4 (by omega)) (freshInCtx_nil _),
     freshInCtx_cons (allFreeBelow_not_mem (N := 4) hH4 (by omega)) (freshInCtx_nil _),
     freshInCtx_cons (allFreeBelow_not_mem (N := 4) hH4 (by omega)) (freshInCtx_nil _),
     freshInCtx_cons (allFreeBelow_not_mem (N := 4) hH4 (by omega)) (freshInCtx_nil _)⟩
    ⟨allFreeBelow_not_mem (N := 4) hQ4 (by omega), allFreeBelow_not_mem (N := 4) hQ4 (by omega),
     allFreeBelow_not_mem (N := 4) hQ4 (by omega), allFreeBelow_not_mem (N := 4) hQ4 (by omega)⟩
    ⟨by simp [consO_vars, Term.vars], by simp [consO_vars, Term.vars], by simp [consO_vars, Term.vars], by simp [consO_vars, Term.vars]⟩
    ⟨by simp [consO_vars, Term.vars], by simp [consO_vars, Term.vars], by simp [consO_vars, Term.vars], by simp [consO_vars, Term.vars]⟩
    ⟨by simp [Term.vars], by simp [Term.vars], by simp [Term.vars], by simp [Term.vars]⟩
    assumeHead
    (botE (negE zero_ne_one (andER assumeHead)))
    (botE (negE (consO_ne_zero (.var 0) (.var 1)) (andEL assumeHead)))
    (botE (negE zero_ne_two (andER (andER assumeHead)))) ?_
  haveP hEqA := consO_inj (andEL assumeHead)
  haveP hEqB := consO_inj (andEL (andER assumeHead))
  refine orE3 (andER (andER assumeHead)) ?_ ?_ ?_
  · exact orIL (cmpO_congr (termBelow_var (by omega)) (termBelow_var (by omega)) (termBelow_zero 800)
      (termBelow_var (by omega)) (termBelow_var (by omega)) (termBelow_zero 800)
      (eqSymm (andEL (weakHead hEqA))) (eqSymm (andEL (weakHead hEqB))) (eqRefl .zero) (andER assumeHead))
  · exact botE (negE zero_ne_two (andEL assumeHead))
  · haveP hEqE := cmpO_eq_imp_eq (termBelow_var (by omega)) (termBelow_var (by omega)) (andEL assumeHead)
    exact orIR (andI (eqTrans (andEL (weakHead hEqA)) (eqTrans hEqE (eqSymm (andEL (weakHead hEqB)))))
      (cmpO_congr (termBelow_var (by omega)) (termBelow_var (by omega)) (termBelow_zero 800)
        (termBelow_var (by omega)) (termBelow_var (by omega)) (termBelow_zero 800)
        (eqSymm (andER (weakHead hEqA))) (eqSymm (andER (weakHead hEqB))) (eqRefl .zero) (andER assumeHead)))

theorem ltO_cons_elim {Γ : List Form} {e1 r1 e2 r2 : Term}
    (he1 : TermBelow 800 e1) (hr1 : TermBelow 800 r1) (he2 : TermBelow 800 e2) (hr2 : TermBelow 800 r2)
    (h : Prov Γ (LtO (consO e1 r1) (consO e2 r2))) :
    Prov Γ (.or (LtO e1 e2) (.and (.eq e1 e2) (LtO r1 r2))) := by
  have hi := inst0123 (Γ := Γ) ltO_cons_elim_closed
    (allBoundIn_imp (hornDerivable_boundIn cmpBody_valid _)
      (allBoundIn_or (hornDerivable_boundIn cmpBody_valid _)
        (allBoundIn_and (allBoundIn_eq _ _ _ _) (hornDerivable_boundIn cmpBody_valid _)))) he1 hr1 he2 hr2
  simp only [Form.subst, form_subst_or, form_subst_and, consO_subst,
    cmpO_subst (x := 0) (Or.inl (by omega)), cmpO_subst (x := 1) (Or.inl (by omega)),
    cmpO_subst (x := 2) (Or.inl (by omega)), cmpO_subst (x := 3) (Or.inl (by omega)),
    cmpO_subst (x := 906) (Or.inr (by omega)), cmpO_subst (x := 907) (Or.inr (by omega)),
    cmpO_subst (x := 908) (Or.inr (by omega)), cmpO_subst (x := 909) (Or.inr (by omega)),
    Term.subst, ↓reduceIte,
    show (1 : Nat) ≠ 0 by omega, show (2 : Nat) ≠ 0 by omega, show (3 : Nat) ≠ 0 by omega,
    show (2 : Nat) ≠ 1 by omega, show (3 : Nat) ≠ 1 by omega, show (3 : Nat) ≠ 2 by omega,
    show (906 : Nat) ≠ 1 by omega, show (906 : Nat) ≠ 2 by omega, show (906 : Nat) ≠ 3 by omega,
    show (907 : Nat) ≠ 2 by omega, show (907 : Nat) ≠ 3 by omega, show (908 : Nat) ≠ 3 by omega,
    show (907 : Nat) ≠ 906 by omega, show (908 : Nat) ≠ 906 by omega, show (909 : Nat) ≠ 906 by omega,
    show (908 : Nat) ≠ 907 by omega, show (909 : Nat) ≠ 907 by omega, show (909 : Nat) ≠ 908 by omega,
    term_subst_of_not_free e1 907 _ (termBelow_not_mem he1 (by omega)),
    term_subst_of_not_free e1 908 _ (termBelow_not_mem he1 (by omega)),
    term_subst_of_not_free e1 909 _ (termBelow_not_mem he1 (by omega)),
    term_subst_of_not_free r1 908 _ (termBelow_not_mem hr1 (by omega)),
    term_subst_of_not_free r1 909 _ (termBelow_not_mem hr1 (by omega)),
    term_subst_of_not_free e2 909 _ (termBelow_not_mem he2 (by omega))] at hi
  exact impE hi h

theorem ltO_cons_intro_head {Γ : List Form} {e1 r1 e2 r2 : Term}
    (he1 : TermBelow 800 e1) (hr1 : TermBelow 800 r1) (he2 : TermBelow 800 e2) (hr2 : TermBelow 800 r2)
    (h : Prov Γ (LtO e1 e2)) : Prov Γ (LtO (consO e1 r1) (consO e2 r2)) :=
  cmpO_cons_cons he1 hr1 he2 hr2 (termBelow_zero 800) (orIL (andI (eqRefl .zero) h))

theorem ltO_cons_intro_tail {Γ : List Form} {e r1 r2 : Term}
    (he : TermBelow 800 e) (hr1 : TermBelow 800 r1) (hr2 : TermBelow 800 r2)
    (hraw : Prov Γ (IsRawE0 e)) (h : Prov Γ (LtO r1 r2)) :
    Prov Γ (LtO (consO e r1) (consO e r2)) :=
  cmpO_cons_cons he hr1 he hr2 (termBelow_zero 800) (orIR (orIR (andI (cmpO_eq_refl he hraw) h)))

/-- Transitivity of `LtO`. -/
theorem ltO_trans_closed :
    Derives (.all 0 (.all 1 (.all 2 (.imp (LtO (.var 0) (.var 1))
      (.imp (LtO (.var 1) (.var 2)) (LtO (.var 0) (.var 2))))))) := by
  let F := Form.all 700 (.imp (LtO (.var 0) (.var 1)) (.imp (LtO (.var 1) (.var 700)) (LtO (.var 0) (.var 700))))
  have hBF : ValidIndBound F := validIndBound_all ⟨by omega, by omega⟩
    (validIndBound_of_boundIn (allBoundIn_imp (hornDerivable_boundIn cmpBody_valid _)
      (allBoundIn_imp (hornDerivable_boundIn cmpBody_valid _) (hornDerivable_boundIn cmpBody_valid _))))
  have hFF : AllFreeBelow 2 F := allFreeBelow_all fun z hz => by
    simp only [Form.freeVars, List.mem_append] at hz
    rcases hz with h1 | (h2 | h3)
    · have := (pair3T_vars _ _ _ z).mp (hornDerivable_freeVars cmpBody_valid _ z h1)
      simp only [Term.vars, List.mem_singleton, List.not_mem_nil, or_false] at this; omega
    · have := (pair3T_vars _ _ _ z).mp (hornDerivable_freeVars cmpBody_valid _ z h2)
      simp only [Term.vars, List.mem_singleton, List.not_mem_nil, or_false] at this; omega
    · have := (pair3T_vars _ _ _ z).mp (hornDerivable_freeVars cmpBody_valid _ z h3)
      simp only [Term.vars, List.mem_singleton, List.not_mem_nil, or_false] at this; omega
  have hMain : Derives (.all 0 (.all 1 F)) := by
    refine strongIndSum2 hBF hFF ?_
    have hIHLow := allFreeBelow_IH2 hFF
    refine allI 700 (freshInCtx_cons (allFreeBelow_not_mem (N := 2) hIHLow (by omega)) (freshInCtx_nil _)) (impI (impI ?_))
    have hCtxT : ∀ f ∈ [LtO (.var 1) (.var 700), LtO (.var 0) (.var 1),
        .all 790 (.all 791 (.imp (.lt (.add (.var 790) (.var 791)) (.add (.var 0) (.var 1)))
          ((F.subst 0 (.var 790)).subst 1 (.var 791))))],
        ∀ v, (2 ≤ v ∧ v < 700) ∨ 800 ≤ v → v ∉ f.freeVars := by
      intro f hf v hv
      rcases List.mem_cons.mp hf with rfl | h1
      · exact hornDerivable_not_free cmpBody_valid (by simp [pair3T_vars, Term.vars]; omega)
      · rcases List.mem_cons.mp h1 with rfl | h2
        · exact hornDerivable_not_free cmpBody_valid (by simp [pair3T_vars, Term.vars]; omega)
        · have he := List.mem_singleton.mp h2; subst he; exact allFreeBelow_not_mem (N := 2) hIHLow (by omega)
    have hQnf : ∀ v, (2 ≤ v ∧ v < 700) ∨ 800 ≤ v → v ∉ (LtO (.var 0) (.var 700)).freeVars := fun v hv =>
      hornDerivable_not_free cmpBody_valid (by simp [pair3T_vars, Term.vars]; omega)
    have hQlow : AllFreeBelow 800 (LtO (.var 0) (.var 700)) :=
      allFreeBelow_horn cmpBody_valid (termBelow_pair3T (termBelow_var (by omega)) (termBelow_var (by omega)) (termBelow_zero 800))
    refine cmpO_cases 10 11 12 13 (termBelow_var (by omega)) (termBelow_var (by omega)) (termBelow_zero 800)
      ⟨by omega, by omega, by omega, by omega⟩
      (fun y hy => fun f hf => hCtxT f hf y (Or.inr hy)) hQlow
      ⟨fun f hf => hCtxT f hf 10 (Or.inl (by omega)), fun f hf => hCtxT f hf 11 (Or.inl (by omega)),
       fun f hf => hCtxT f hf 12 (Or.inl (by omega)), fun f hf => hCtxT f hf 13 (Or.inl (by omega))⟩
      ⟨hQnf 10 (Or.inl (by omega)), hQnf 11 (Or.inl (by omega)), hQnf 12 (Or.inl (by omega)), hQnf 13 (Or.inl (by omega))⟩
      ⟨by simp [Term.vars], by simp [Term.vars], by simp [Term.vars], by simp [Term.vars]⟩
      ⟨by simp [Term.vars], by simp [Term.vars], by simp [Term.vars], by simp [Term.vars]⟩
      ⟨by simp [Term.vars], by simp [Term.vars], by simp [Term.vars], by simp [Term.vars]⟩
      (weakHead assumeHead)
      (botE (negE zero_ne_one (andER assumeHead))) ?_ (botE (negE zero_ne_two (andER (andER assumeHead)))) ?_
    · -- Case 0 = 0 ∧ 1 = consO 10 11
      refine cmpO_cases 20 21 22 23 (termBelow_var (by omega)) (termBelow_var (by omega)) (termBelow_zero 800)
        ⟨by omega, by omega, by omega, by omega⟩
        (fun y hy => freshInCtx_cons (by simp [Form.and, Form.freeVars, consO_vars, Term.vars]; omega) (fun f hf => hCtxT f hf y (Or.inr hy))) hQlow
        ⟨freshInCtx_cons (by simp [Form.and, Form.freeVars, consO_vars, Term.vars]) (fun f hf => hCtxT f hf 20 (Or.inl (by omega))),
         freshInCtx_cons (by simp [Form.and, Form.freeVars, consO_vars, Term.vars]) (fun f hf => hCtxT f hf 21 (Or.inl (by omega))),
         freshInCtx_cons (by simp [Form.and, Form.freeVars, consO_vars, Term.vars]) (fun f hf => hCtxT f hf 22 (Or.inl (by omega))),
         freshInCtx_cons (by simp [Form.and, Form.freeVars, consO_vars, Term.vars]) (fun f hf => hCtxT f hf 23 (Or.inl (by omega)))⟩
        ⟨hQnf 20 (Or.inl (by omega)), hQnf 21 (Or.inl (by omega)), hQnf 22 (Or.inl (by omega)), hQnf 23 (Or.inl (by omega))⟩
        ⟨by simp [Term.vars], by simp [Term.vars], by simp [Term.vars], by simp [Term.vars]⟩
        ⟨by simp [Term.vars], by simp [Term.vars], by simp [Term.vars], by simp [Term.vars]⟩
        ⟨by simp [Term.vars], by simp [Term.vars], by simp [Term.vars], by simp [Term.vars]⟩
        (weakHead assumeHead)
        (botE (negE zero_ne_one (andER assumeHead)))
        (botE (negE (consO_ne_zero (.var 10) (.var 11)) (eqTrans (eqSymm (andEL (andER (weakHead assumeHead)))) (andEL assumeHead))))
        (botE (negE zero_ne_two (andER (andER assumeHead))))
        (cmpO_congr (termBelow_zeroO 800) (termBelow_consO (termBelow_var (by omega)) (termBelow_var (by omega))) (termBelow_zero 800)
          (termBelow_var (by omega)) (termBelow_var (by omega)) (termBelow_zero 800)
          (eqSymm (andEL (weakHead assumeHead))) (eqSymm (andEL (andER assumeHead))) (eqRefl .zero)
          (cmpO_zero_cons (termBelow_var (by omega)) (termBelow_var (by omega))))
    · -- Case 0 = consO 10 11 ∧ 1 = consO 12 13
      have hC4NF : ∀ v, (20 ≤ v ∧ v < 700) ∨ 800 ≤ v →
          v ∉ (Form.and (.eq (.var 0) (consO (.var 10) (.var 11)))
                (.and (.eq (.var 1) (consO (.var 12) (.var 13)))
                  (.or (.and (.eq .zero .zero) (LtO (.var 10) (.var 12)))
                  (.or (.and (.eq .zero (.succ (.succ .zero))) (GtO (.var 10) (.var 12)))
                       (.and (EqO (.var 10) (.var 12)) (LtO (.var 11) (.var 13))))))).freeVars := fun v hv =>
        not_mem_freeVars_and (by simp [Form.freeVars, consO_vars, Term.vars]; omega)
          (not_mem_freeVars_and (by simp [Form.freeVars, consO_vars, Term.vars]; omega)
            (not_mem_freeVars_or
              (not_mem_freeVars_and (by simp [Form.freeVars, Term.vars]) (hornDerivable_not_free cmpBody_valid (by simp [pair3T_vars, Term.vars]; omega)))
              (not_mem_freeVars_or
                (not_mem_freeVars_and (by simp [Form.freeVars, Term.vars]) (hornDerivable_not_free cmpBody_valid (by simp [pair3T_vars, Term.vars]; omega)))
                (not_mem_freeVars_and (hornDerivable_not_free cmpBody_valid (by simp [pair3T_vars, Term.vars]; omega))
                  (hornDerivable_not_free cmpBody_valid (by simp [pair3T_vars, Term.vars]; omega))))))
      refine cmpO_cases 20 21 22 23 (termBelow_var (by omega)) (termBelow_var (by omega)) (termBelow_zero 800)
        ⟨by omega, by omega, by omega, by omega⟩
        (fun y hy => freshInCtx_cons (hC4NF y (Or.inr hy)) (fun f hf => hCtxT f hf y (Or.inr hy))) hQlow
        ⟨freshInCtx_cons (hC4NF 20 (Or.inl (by omega))) (fun f hf => hCtxT f hf 20 (Or.inl (by omega))),
         freshInCtx_cons (hC4NF 21 (Or.inl (by omega))) (fun f hf => hCtxT f hf 21 (Or.inl (by omega))),
         freshInCtx_cons (hC4NF 22 (Or.inl (by omega))) (fun f hf => hCtxT f hf 22 (Or.inl (by omega))),
         freshInCtx_cons (hC4NF 23 (Or.inl (by omega))) (fun f hf => hCtxT f hf 23 (Or.inl (by omega)))⟩
        ⟨hQnf 20 (Or.inl (by omega)), hQnf 21 (Or.inl (by omega)), hQnf 22 (Or.inl (by omega)), hQnf 23 (Or.inl (by omega))⟩
        ⟨by simp [Term.vars], by simp [Term.vars], by simp [Term.vars], by simp [Term.vars]⟩
        ⟨by simp [Term.vars], by simp [Term.vars], by simp [Term.vars], by simp [Term.vars]⟩
        ⟨by simp [Term.vars], by simp [Term.vars], by simp [Term.vars], by simp [Term.vars]⟩
        (weakHead assumeHead)
        (botE (negE zero_ne_one (andER assumeHead)))
        (botE (negE (consO_ne_zero (.var 12) (.var 13)) (eqTrans (eqSymm (andEL (andER (weakHead assumeHead)))) (andEL assumeHead))))
        (botE (negE zero_ne_two (andER (andER assumeHead)))) ?_
      haveP hEq1 := consO_inj (eqTrans (eqSymm (andEL assumeHead)) (andEL (andER (weakHead assumeHead))))
      haveP hLtE := ltRwR (.add (.var 10) (.var 12))
        (congrAdd (eqSymm (andEL (weakHead assumeHead))) (eqSymm (andEL (andER (weakHead assumeHead)))))
        (addLtAdd (consO_head_lt (.var 10) (.var 11)) (consO_head_lt (.var 12) (.var 13)))
      haveP hLtT := ltRwR (.add (.var 11) (.var 13))
        (congrAdd (eqSymm (andEL (weakHead assumeHead))) (eqSymm (andEL (andER (weakHead assumeHead)))))
        (addLtAdd (consO_tail_lt (.var 10) (.var 11)) (consO_tail_lt (.var 12) (.var 13)))
      haveP hIHE := useIH2 hBF (weakHead (weakHead (weakHead (weakHead assumeHead))))
        (termBelow_var (by omega)) (termBelow_var (by omega)) hLtE
      simp only [F, Form.subst, cmpO_subst (x := 0) (Or.inl (by omega)), cmpO_subst (x := 1) (Or.inl (by omega)),
        cmpO_subst (x := 790) (Or.inl (by omega)), cmpO_subst (x := 791) (Or.inl (by omega)),
        Term.subst, ↓reduceIte,
        show (700 : Nat) ≠ 0 by omega, show (700 : Nat) ≠ 1 by omega, show (700 : Nat) ≠ 790 by omega, show (700 : Nat) ≠ 791 by omega,
        show (1 : Nat) ≠ 0 by omega, show (790 : Nat) ≠ 1 by omega, show (791 : Nat) ≠ 790 by omega, show (10 : Nat) ≠ 791 by omega] at hIHE
      haveP hIHT := useIH2 hBF (weakHead (weakHead (weakHead (weakHead assumeHead))))
        (termBelow_var (by omega)) (termBelow_var (by omega)) hLtT
      simp only [F, Form.subst, cmpO_subst (x := 0) (Or.inl (by omega)), cmpO_subst (x := 1) (Or.inl (by omega)),
        cmpO_subst (x := 790) (Or.inl (by omega)), cmpO_subst (x := 791) (Or.inl (by omega)),
        Term.subst, ↓reduceIte,
        show (700 : Nat) ≠ 0 by omega, show (700 : Nat) ≠ 1 by omega, show (700 : Nat) ≠ 790 by omega, show (700 : Nat) ≠ 791 by omega,
        show (1 : Nat) ≠ 0 by omega, show (790 : Nat) ≠ 1 by omega, show (791 : Nat) ≠ 790 by omega, show (11 : Nat) ≠ 791 by omega] at hIHT
      refine orE3 (andER (andER (weakHead assumeHead))) ?_ (botE (negE zero_ne_two (andEL assumeHead))) ?_
      · -- LtO 10 12
        refine orE3 (andER (andER (weakHead assumeHead))) ?_ (botE (negE zero_ne_two (andEL assumeHead))) ?_
        · -- LtO 20 22
          haveP h12_22 := cmpO_congr (termBelow_var (by omega)) (termBelow_var (by omega)) (termBelow_zero 800)
            (termBelow_var (by omega)) (termBelow_var (by omega)) (termBelow_zero 800)
            (andEL (weakHead (weakHead hEq1))) (eqRefl _) (eqRefl .zero) (andER assumeHead)
          haveP hIE22 := allE 700 (.var 22) _ (safe_of_boundIn_below (allBoundIn_imp (cmpO_boundIn _ _ _)
            (allBoundIn_imp (cmpO_boundIn _ _ _) (cmpO_boundIn _ _ _))) (termBelow_var (by omega)))
            (weakHead (weakHead hIHE))
          simp only [Form.subst, cmpO_subst (x := 700) (Or.inl (by omega)), Term.subst, ↓reduceIte,
            show (10 : Nat) ≠ 700 by omega, show (12 : Nat) ≠ 700 by omega] at hIE22
          haveP h10_22 := impE (impE hIE22 (andER (weakHead assumeHead))) h12_22
          exact cmpO_congr (termBelow_consO (termBelow_var (by omega)) (termBelow_var (by omega)))
            (termBelow_consO (termBelow_var (by omega)) (termBelow_var (by omega))) (termBelow_zero 800)
            (termBelow_var (by omega)) (termBelow_var (by omega)) (termBelow_zero 800)
            (eqSymm (andEL (weakHead (weakHead (weakHead assumeHead))))) (eqSymm (andEL (andER (weakHead (weakHead assumeHead))))) (eqRefl .zero)
            (ltO_cons_intro_head (termBelow_var (by omega)) (termBelow_var (by omega)) (termBelow_var (by omega)) (termBelow_var (by omega)) h10_22)
        · -- EqO 20 22 ∧ LtO 21 23
          haveP h20_22 := cmpO_eq_imp_eq (termBelow_var (by omega)) (termBelow_var (by omega)) (andEL assumeHead)
          haveP h10_22 := cmpO_congr (termBelow_var (by omega)) (termBelow_var (by omega)) (termBelow_zero 800)
            (termBelow_var (by omega)) (termBelow_var (by omega)) (termBelow_zero 800)
            (eqRefl _) (eqTrans (eqSymm (andEL (weakHead (weakHead hEq1)))) h20_22) (eqRefl .zero) (andER (weakHead assumeHead))
          exact cmpO_congr (termBelow_consO (termBelow_var (by omega)) (termBelow_var (by omega)))
            (termBelow_consO (termBelow_var (by omega)) (termBelow_var (by omega))) (termBelow_zero 800)
            (termBelow_var (by omega)) (termBelow_var (by omega)) (termBelow_zero 800)
            (eqSymm (andEL (weakHead (weakHead (weakHead assumeHead))))) (eqSymm (andEL (andER (weakHead (weakHead assumeHead))))) (eqRefl .zero)
            (ltO_cons_intro_head (termBelow_var (by omega)) (termBelow_var (by omega)) (termBelow_var (by omega)) (termBelow_var (by omega)) h10_22)
      · -- EqO 10 12 ∧ LtO 11 13
        haveP h10_12 := cmpO_eq_imp_eq (termBelow_var (by omega)) (termBelow_var (by omega)) (andEL assumeHead)
        refine orE3 (andER (andER (weakHead assumeHead))) ?_ (botE (negE zero_ne_two (andEL assumeHead))) ?_
        · -- LtO 20 22
          haveP h10_22 := cmpO_congr (termBelow_var (by omega)) (termBelow_var (by omega)) (termBelow_zero 800)
            (termBelow_var (by omega)) (termBelow_var (by omega)) (termBelow_zero 800)
            (eqTrans (andEL (weakHead (weakHead hEq1))) (eqSymm (weakHead h10_12))) (eqRefl _) (eqRefl .zero) (andER assumeHead)
          exact cmpO_congr (termBelow_consO (termBelow_var (by omega)) (termBelow_var (by omega)))
            (termBelow_consO (termBelow_var (by omega)) (termBelow_var (by omega))) (termBelow_zero 800)
            (termBelow_var (by omega)) (termBelow_var (by omega)) (termBelow_zero 800)
            (eqSymm (andEL (weakHead (weakHead (weakHead assumeHead))))) (eqSymm (andEL (andER (weakHead (weakHead assumeHead))))) (eqRefl .zero)
            (ltO_cons_intro_head (termBelow_var (by omega)) (termBelow_var (by omega)) (termBelow_var (by omega)) (termBelow_var (by omega)) h10_22)
        · -- EqO 20 22 ∧ LtO 21 23
          haveP hEq10_22 := cmpO_congr (termBelow_var (by omega)) (termBelow_var (by omega)) (termBelow_succ (termBelow_zero 800))
            (termBelow_var (by omega)) (termBelow_var (by omega)) (termBelow_succ (termBelow_zero 800))
            (eqTrans (andEL (weakHead (weakHead hEq1))) (eqSymm (weakHead h10_12))) (eqRefl _) (eqRefl _) (andEL assumeHead)
          haveP h13_23 := cmpO_congr (termBelow_var (by omega)) (termBelow_var (by omega)) (termBelow_zero 800)
            (termBelow_var (by omega)) (termBelow_var (by omega)) (termBelow_zero 800)
            (andER (weakHead (weakHead hEq1))) (eqRefl _) (eqRefl .zero) (andER assumeHead)
          haveP hIT23 := allE 700 (.var 23) _ (safe_of_boundIn_below (allBoundIn_imp (cmpO_boundIn _ _ _)
            (allBoundIn_imp (cmpO_boundIn _ _ _) (cmpO_boundIn _ _ _))) (termBelow_var (by omega)))
            (weakHead (weakHead hIHT))
          simp only [Form.subst, cmpO_subst (x := 700) (Or.inl (by omega)), Term.subst, ↓reduceIte,
            show (11 : Nat) ≠ 700 by omega, show (13 : Nat) ≠ 700 by omega] at hIT23
          haveP h11_23 := impE (impE hIT23 (andER (weakHead assumeHead))) h13_23
          exact cmpO_congr (termBelow_consO (termBelow_var (by omega)) (termBelow_var (by omega)))
            (termBelow_consO (termBelow_var (by omega)) (termBelow_var (by omega))) (termBelow_zero 800)
            (termBelow_var (by omega)) (termBelow_var (by omega)) (termBelow_zero 800)
            (eqSymm (andEL (weakHead (weakHead (weakHead assumeHead))))) (eqSymm (andEL (andER (weakHead (weakHead assumeHead))))) (eqRefl .zero)
            (cmpO_cons_cons (termBelow_var (by omega)) (termBelow_var (by omega))
              (termBelow_var (by omega)) (termBelow_var (by omega)) (termBelow_zero 800)
              (orIR (orIR (andI hEq10_22 h11_23))))
  refine allI 0 (freshInCtx_nil _) (allI 1 (freshInCtx_nil _) (allI 2 (freshInCtx_nil _) ?_))
  have h01 := allE_self 1 _ (allE_self 0 _ (ofDerives (Γ := []) hMain))
  have h2 := allE 700 (.var 2) _ (safe_of_boundIn_below (allBoundIn_imp (cmpO_boundIn _ _ _)
    (allBoundIn_imp (cmpO_boundIn _ _ _) (cmpO_boundIn _ _ _))) (termBelow_var (by omega))) h01
  simp only [Form.subst, cmpO_subst (x := 700) (Or.inl (by omega)), Term.subst, ↓reduceIte,
    show (0 : Nat) ≠ 700 by omega, show (1 : Nat) ≠ 700 by omega] at h2
  exact h2

theorem ltO_trans {Γ : List Form} {a b c : Term}
    (ha : TermBelow 800 a) (hb : TermBelow 800 b) (hc : TermBelow 800 c)
    (h1 : Prov Γ (LtO a b)) (h2 : Prov Γ (LtO b c)) : Prov Γ (LtO a c) := by
  have hi := inst012 (Γ := Γ) ltO_trans_closed
    (allBoundIn_imp (hornDerivable_boundIn cmpBody_valid _)
      (allBoundIn_imp (hornDerivable_boundIn cmpBody_valid _) (hornDerivable_boundIn cmpBody_valid _))) ha hb hc
  simp only [Form.subst, cmpO_subst (x := 0) (Or.inl (by omega)), cmpO_subst (x := 1) (Or.inl (by omega)),
    cmpO_subst (x := 2) (Or.inl (by omega)), cmpO_subst (x := 906) (Or.inr (by omega)),
    cmpO_subst (x := 907) (Or.inr (by omega)), cmpO_subst (x := 908) (Or.inr (by omega)),
    Term.subst, ↓reduceIte,
    show (1 : Nat) ≠ 0 by omega, show (2 : Nat) ≠ 0 by omega, show (2 : Nat) ≠ 1 by omega,
    show (906 : Nat) ≠ 1 by omega, show (906 : Nat) ≠ 2 by omega, show (907 : Nat) ≠ 2 by omega,
    show (907 : Nat) ≠ 906 by omega, show (908 : Nat) ≠ 906 by omega, show (908 : Nat) ≠ 907 by omega,
    term_subst_of_not_free a 907 _ (termBelow_not_mem ha (by omega)),
    term_subst_of_not_free a 908 _ (termBelow_not_mem ha (by omega)),
    term_subst_of_not_free b 908 _ (termBelow_not_mem hb (by omega))] at hi
  exact impE (impE hi h1) h2

theorem leO_trans {Γ : List Form} {a b c : Term}
    (ha : TermBelow 800 a) (hb : TermBelow 800 b) (hc : TermBelow 800 c)
    (h1 : Prov Γ (LeO a b)) (h2 : Prov Γ (LeO b c)) : Prov Γ (LeO a c) :=
  orE h1
    (orE (weakHead h2)
      (orIL (ltO_trans ha hb hc (weakHead assumeHead) assumeHead))
      (orIL (cmpO_congr ha hb (termBelow_zero 800) ha hc (termBelow_zero 800)
        (eqRefl a) assumeHead (eqRefl .zero) (weakHead assumeHead))))
    (orE (weakHead h2)
      (orIL (cmpO_congr hb hc (termBelow_zero 800) ha hc (termBelow_zero 800)
        (eqSymm (weakHead assumeHead)) (eqRefl c) (eqRefl .zero) assumeHead))
      (orIR (eqTrans (weakHead assumeHead) assumeHead)))

/-! ## 8. `IsCNF` Intro, Elim, `IsRawE0` Embedding & Constants -/

theorem isCNF_eval_subst (t : Term) :
    (isCNFBody.eval (hornDerivable isCNFBody)).subst hornV t =
    .or (.eq t zeroO)
    (.or (.ex hv0 (.and (.eq t (omegaPowO (.var hv0))) (IsCNF (.var hv0))))
         (.ex hv0 (.ex hv1 (.ex hv2
           (.and (.eq t (consO (.var hv0) (consO (.var hv1) (.var hv2))))
           (.and (.or (.eq (.var hv0) (.var hv1)) (LtO (.var hv1) (.var hv0)))
           (.and (IsCNF (.var hv0)) (IsCNF (consO (.var hv1) (.var hv2)))))))))) := by
  simp only [isCNFBody, HornBody.eval, form_subst_or, form_subst_and,
    form_subst_ex_ne (show hv0 ≠ hornV by omega), form_subst_ex_ne (show hv1 ≠ hornV by omega),
    form_subst_ex_ne (show hv2 ≠ hornV by omega), Form.subst, Term.subst,
    consO_subst, cmpO_subst (x := hornV) (Or.inl (by omega)), ↓reduceIte,
    show hv0 ≠ hornV by omega, show hv1 ≠ hornV by omega, show hv2 ≠ hornV by omega]
  rfl

theorem isCNF_congr {Γ : List Form} {a b : Term} (ha : TermBelow 800 a) (hb : TermBelow 800 b)
    (heq : Prov Γ (.eq a b)) (h : Prov Γ (IsCNF a)) : Prov Γ (IsCNF b) :=
  hornDerivable_congr isCNFBody_valid ha hb heq h

theorem isCNF_zero {Γ : List Form} : Prov Γ (IsCNF zeroO) := by
  refine horn_intro isCNFBody_valid (termBelow_zeroO 800) ?_
  rw [isCNF_eval_subst]; exact orIL (eqRefl zeroO)

theorem isCNF_omegaPow_closed :
    Derives (.all 0 (.imp (IsCNF (.var 0)) (IsCNF (omegaPowO (.var 0))))) := by
  refine allI 0 (freshInCtx_nil _) (impI ?_)
  refine horn_intro isCNFBody_valid (termBelow_omegaPowO (termBelow_var (by omega))) ?_
  rw [isCNF_eval_subst]
  refine orIR (orIL (exI hv0 (.var 0) _ (safe_of_boundIn_below
    (allBoundIn_and (allBoundIn_eq _ _ _ _) (isCNF_boundIn _)) (termBelow_var (by omega))) ?_))
  simp only [form_subst_and, Form.subst, omegaPowO_subst, isCNF_subst (x := hv0) (Or.inl (by omega)),
    Term.subst, ↓reduceIte, show (0 : Nat) ≠ hv0 by omega]
  exact andI (eqRefl _) assumeHead

theorem isCNF_omegaPow {Γ : List Form} {e : Term} (he : TermBelow 800 e)
    (h : Prov Γ (IsCNF e)) : Prov Γ (IsCNF (omegaPowO e)) := by
  have hi := inst0 (Γ := Γ) isCNF_omegaPow_closed (allBoundIn_imp (isCNF_boundIn _) (isCNF_boundIn _)) he
  simp only [Form.subst, isCNF_subst (x := 0) (Or.inl (by omega)), omegaPowO_subst, Term.subst, ↓reduceIte] at hi
  exact impE hi h

theorem isCNF_cons_cons_closed :
    Derives (.all 0 (.all 1 (.all 2 (.imp (.or (.eq (.var 0) (.var 1)) (LtO (.var 1) (.var 0)))
      (.imp (IsCNF (.var 0)) (.imp (IsCNF (consO (.var 1) (.var 2)))
        (IsCNF (consO (.var 0) (consO (.var 1) (.var 2)))))))))) := by
  refine allI 0 (freshInCtx_nil _) (allI 1 (freshInCtx_nil _) (allI 2 (freshInCtx_nil _) (impI (impI (impI ?_)))))
  refine horn_intro isCNFBody_valid (termBelow_consO (termBelow_var (by omega))
    (termBelow_consO (termBelow_var (by omega)) (termBelow_var (by omega)))) ?_
  rw [isCNF_eval_subst]
  have hBi : ∀ a b c : Term, AllBoundIn 800 906
      (.and (.eq (consO (.var 0) (consO (.var 1) (.var 2))) (consO a (consO b c)))
      (.and (.or (.eq a b) (LtO b a)) (.and (IsCNF a) (IsCNF (consO b c))))) := fun _ _ _ =>
    allBoundIn_and (allBoundIn_eq _ _ _ _)
      (allBoundIn_and (allBoundIn_or (allBoundIn_eq _ _ _ _) (cmpO_boundIn _ _ _))
        (allBoundIn_and (isCNF_boundIn _) (isCNF_boundIn _)))
  refine orIR (orIR ?_)
  refine exI hv0 (.var 0) _ (safe_of_boundIn_below (allBoundIn_ex (by omega) (by omega)
    (allBoundIn_ex (by omega) (by omega) (hBi _ _ _))) (termBelow_var (by omega))) ?_
  simp only [form_subst_ex_ne (show hv1 ≠ hv0 by omega), form_subst_ex_ne (show hv2 ≠ hv0 by omega),
    form_subst_and, form_subst_or, Form.subst, consO_subst, cmpO_subst (x := hv0) (Or.inl (by omega)),
    isCNF_subst (x := hv0) (Or.inl (by omega)), Term.subst, ↓reduceIte,
    show (0 : Nat) ≠ hv0 by omega, show (1 : Nat) ≠ hv0 by omega, show (2 : Nat) ≠ hv0 by omega,
    show hv1 ≠ hv0 by omega, show hv2 ≠ hv0 by omega]
  refine exI hv1 (.var 1) _ (safe_of_boundIn_below (allBoundIn_ex (by omega) (by omega) (hBi _ _ _)) (termBelow_var (by omega))) ?_
  simp only [form_subst_ex_ne (show hv2 ≠ hv1 by omega), form_subst_and, form_subst_or, Form.subst,
    consO_subst, cmpO_subst (x := hv1) (Or.inl (by omega)), isCNF_subst (x := hv1) (Or.inl (by omega)),
    Term.subst, ↓reduceIte, show (0 : Nat) ≠ hv1 by omega, show (1 : Nat) ≠ hv1 by omega,
    show (2 : Nat) ≠ hv1 by omega, show hv2 ≠ hv1 by omega]
  refine exI hv2 (.var 2) _ (safe_of_boundIn_below (hBi _ _ _) (termBelow_var (by omega))) ?_
  simp only [form_subst_and, form_subst_or, Form.subst, consO_subst,
    cmpO_subst (x := hv2) (Or.inl (by omega)), isCNF_subst (x := hv2) (Or.inl (by omega)),
    Term.subst, ↓reduceIte, show (0 : Nat) ≠ hv2 by omega, show (1 : Nat) ≠ hv2 by omega, show (2 : Nat) ≠ hv2 by omega]
  exact andI (eqRefl _) (andI (weakHead (weakHead assumeHead)) (andI (weakHead assumeHead) assumeHead))

theorem isCNF_cons_cons {Γ : List Form} {e1 e2 r : Term}
    (he1 : TermBelow 800 e1) (he2 : TermBelow 800 e2) (hr : TermBelow 800 r)
    (hle : Prov Γ (.or (.eq e1 e2) (LtO e2 e1)))
    (h1 : Prov Γ (IsCNF e1)) (h2 : Prov Γ (IsCNF (consO e2 r))) :
    Prov Γ (IsCNF (consO e1 (consO e2 r))) := by
  have hi := inst012 (Γ := Γ) isCNF_cons_cons_closed
    (allBoundIn_imp (allBoundIn_or (allBoundIn_eq _ _ _ _) (cmpO_boundIn _ _ _))
      (allBoundIn_imp (isCNF_boundIn _) (allBoundIn_imp (isCNF_boundIn _) (isCNF_boundIn _)))) he1 he2 hr
  simp only [Form.subst, form_subst_or, consO_subst,
    cmpO_subst (x := 0) (Or.inl (by omega)), cmpO_subst (x := 1) (Or.inl (by omega)),
    cmpO_subst (x := 2) (Or.inl (by omega)), cmpO_subst (x := 906) (Or.inr (by omega)),
    cmpO_subst (x := 907) (Or.inr (by omega)), cmpO_subst (x := 908) (Or.inr (by omega)),
    isCNF_subst (x := 0) (Or.inl (by omega)), isCNF_subst (x := 1) (Or.inl (by omega)),
    isCNF_subst (x := 2) (Or.inl (by omega)), isCNF_subst (x := 906) (Or.inr (by omega)),
    isCNF_subst (x := 907) (Or.inr (by omega)), isCNF_subst (x := 908) (Or.inr (by omega)),
    Term.subst, ↓reduceIte,
    show (1 : Nat) ≠ 0 by omega, show (2 : Nat) ≠ 0 by omega, show (2 : Nat) ≠ 1 by omega,
    show (906 : Nat) ≠ 1 by omega, show (906 : Nat) ≠ 2 by omega, show (907 : Nat) ≠ 2 by omega,
    show (907 : Nat) ≠ 906 by omega, show (908 : Nat) ≠ 906 by omega, show (908 : Nat) ≠ 907 by omega,
    term_subst_of_not_free e1 907 _ (termBelow_not_mem he1 (by omega)),
    term_subst_of_not_free e1 908 _ (termBelow_not_mem he1 (by omega)),
    term_subst_of_not_free e2 908 _ (termBelow_not_mem he2 (by omega))] at hi
  exact impE (impE (impE hi hle) h1) h2

theorem isCNF_elim {Γ : List Form} {a : Term} (ha : TermBelow 800 a) (h : Prov Γ (IsCNF a)) :
    Prov Γ (.or (.eq a zeroO)
           (.or (.ex hv0 (.and (.eq a (omegaPowO (.var hv0))) (IsCNF (.var hv0))))
                (.ex hv0 (.ex hv1 (.ex hv2
                  (.and (.eq a (consO (.var hv0) (consO (.var hv1) (.var hv2))))
                  (.and (.or (.eq (.var hv0) (.var hv1)) (LtO (.var hv1) (.var hv0)))
                  (.and (IsCNF (.var hv0)) (IsCNF (consO (.var hv1) (.var hv2))))))))))) := by
  have he := horn_elim isCNFBody_valid ha h
  rwa [isCNF_eval_subst] at he

theorem isCNF_cases {Γ : List Form} {a : Term} {q : Form} (v1 v2 v3 : Nat)
    (ha : TermBelow 800 a) (hvlt : v1 < v2 ∧ v2 < v3 ∧ v3 < 800)
    (hΓLow : ∀ y, 800 ≤ y → FreshInCtx y Γ) (hqLow : AllFreeBelow 800 q)
    (hvΓ : FreshInCtx v1 Γ ∧ FreshInCtx v2 Γ ∧ FreshInCtx v3 Γ)
    (hvq : v1 ∉ q.freeVars ∧ v2 ∉ q.freeVars ∧ v3 ∉ q.freeVars)
    (hva : v1 ∉ a.vars ∧ v2 ∉ a.vars ∧ v3 ∉ a.vars)
    (h : Prov Γ (IsCNF a))
    (hZero : Prov (.eq a zeroO :: Γ) q)
    (hPow : Prov (.and (.eq a (omegaPowO (.var v1))) (IsCNF (.var v1)) :: Γ) q)
    (hCC : Prov (.and (.eq a (consO (.var v1) (consO (.var v2) (.var v3))))
                 (.and (.or (.eq (.var v1) (.var v2)) (LtO (.var v2) (.var v1)))
                 (.and (IsCNF (.var v1)) (IsCNF (consO (.var v2) (.var v3))))) :: Γ) q) :
    Prov Γ q := by
  refine orE3 (isCNF_elim ha h) hZero ?_ ?_
  · refine exE_as hv0 v1 assumeHead (allBoundIn_and (allBoundIn_eq _ _ _ _) (isCNF_boundIn _)) (by omega)
      (freshInCtx_cons (not_mem_freeVars_ex_self hv0 _) (hΓLow hv0 (by omega)))
      (allFreeBelow_not_mem hqLow (by omega))
      (freshInCtx_cons (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_and
        (by simp [Form.freeVars, consO_vars, Term.vars]; exact ⟨hva.1, by omega⟩)
        (hornDerivable_not_free isCNFBody_valid (by simp [Term.vars]; omega))))) hvΓ.1)
      hvq.1
      (not_mem_freeVars_and (by simp [Form.freeVars, consO_vars, Term.vars]; exact ⟨hva.1, by omega⟩)
        (hornDerivable_not_free isCNFBody_valid (by simp [Term.vars]; omega))) ?_
    simp only [form_subst_and, Form.subst, omegaPowO_subst, isCNF_subst (x := hv0) (Or.inl (by omega)),
      Term.subst, ↓reduceIte, term_subst_of_not_free a hv0 _ (termBelow_not_mem ha (by omega))]
    exact weakSub (fun f hf => by
      rcases List.mem_cons.mp hf with rfl | hm; exact List.mem_cons_self; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hm)) hPow
  · have hPnf : ∀ v, v < 800 → v ∉ a.vars →
        v ∉ (Form.and (.eq a (consO (.var hv0) (consO (.var hv1) (.var hv2))))
              (.and (.or (.eq (.var hv0) (.var hv1)) (LtO (.var hv1) (.var hv0)))
              (.and (IsCNF (.var hv0)) (IsCNF (consO (.var hv1) (.var hv2)))))).freeVars := fun v hv hva' =>
      not_mem_freeVars_and (by simp [Form.freeVars, consO_vars, Term.vars]; exact ⟨hva', by omega, by omega, by omega⟩)
        (not_mem_freeVars_and (not_mem_freeVars_or (by simp [Form.freeVars, Term.vars]; omega)
            (hornDerivable_not_free cmpBody_valid (by simp [pair3T_vars, Term.vars]; omega)))
          (not_mem_freeVars_and (hornDerivable_not_free isCNFBody_valid (by simp [Term.vars]; omega))
            (hornDerivable_not_free isCNFBody_valid (by simp [consO_vars, Term.vars]; omega))))
    refine exE3_as hv0 hv1 hv2 v1 v2 v3 assumeHead ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
      (allBoundIn_and (allBoundIn_eq _ _ _ _) (allBoundIn_and
        (allBoundIn_or (allBoundIn_eq _ _ _ _) (cmpO_boundIn _ _ _))
        (allBoundIn_and (isCNF_boundIn _) (isCNF_boundIn _))))
      hvlt
      ⟨freshInCtx_cons (not_mem_freeVars_ex_self hv0 _) (hΓLow hv0 (by omega)),
       freshInCtx_cons (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex_self hv1 _))) (hΓLow hv1 (by omega)),
       freshInCtx_cons (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex_self hv2 _))))) (hΓLow hv2 (by omega))⟩
      ⟨allFreeBelow_not_mem hqLow (by omega), allFreeBelow_not_mem hqLow (by omega), allFreeBelow_not_mem hqLow (by omega)⟩
      ⟨freshInCtx_cons (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (hPnf v1 (by omega) hva.1))))))) hvΓ.1,
       freshInCtx_cons (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (hPnf v2 (by omega) hva.2.1))))))) hvΓ.2.1,
       freshInCtx_cons (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (hPnf v3 (by omega) hva.2.2))))))) hvΓ.2.2⟩
      hvq ⟨hPnf v1 (by omega) hva.1, hPnf v2 (by omega) hva.2.1, hPnf v3 (by omega) hva.2.2⟩ ?_
    simp only [form_subst_and, form_subst_or, Form.subst, consO_subst,
      cmpO_subst (x := hv0) (Or.inl (by omega)), cmpO_subst (x := hv1) (Or.inl (by omega)), cmpO_subst (x := hv2) (Or.inl (by omega)),
      isCNF_subst (x := hv0) (Or.inl (by omega)), isCNF_subst (x := hv1) (Or.inl (by omega)), isCNF_subst (x := hv2) (Or.inl (by omega)),
      Term.subst, ↓reduceIte,
      show hv1 ≠ hv0 by omega, show hv2 ≠ hv0 by omega, show hv2 ≠ hv1 by omega,
      show v1 ≠ hv1 by omega, show v1 ≠ hv2 by omega, show v2 ≠ hv2 by omega,
      term_subst_of_not_free a hv0 _ (termBelow_not_mem ha (by omega)),
      term_subst_of_not_free a hv1 _ (termBelow_not_mem ha (by omega)),
      term_subst_of_not_free a hv2 _ (termBelow_not_mem ha (by omega))]
    exact weakSub (fun f hf => by
      rcases List.mem_cons.mp hf with rfl | hm; exact List.mem_cons_self; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hm)) hCC

theorem isCNF_to_raw_closed : Derives (.all 0 (.imp (IsCNF (.var 0)) (IsRawE0 (.var 0)))) := by
  let F := Form.imp (IsCNF (.var 0)) (IsRawE0 (.var 0))
  have hBF : ValidIndBound F := validIndBound_of_boundIn (allBoundIn_imp (isCNF_boundIn _) (isRawE0_boundIn _))
  have hF1 : AllFreeBelow 1 F := allFreeBelow_imp (allFreeBelow_horn isCNFBody_valid (termBelow_var (by omega)))
    (allFreeBelow_horn rawE0Body_valid (termBelow_var (by omega)))
  have hFF : AllFreeBelow 700 F := allFreeBelow_mono (by omega) hF1
  refine strongInd1 hBF (impI ?_)
  have hIHLow := allFreeBelow_IH1 hF1
  have hCtx1 : ∀ f ∈ [IsCNF (.var 0), .all 790 (.imp (.lt (.var 790) (.var 0)) (F.subst 0 (.var 790)))], AllFreeBelow 1 f := by
    intro f hf; rcases List.mem_cons.mp hf with rfl | h'
    · exact allFreeBelow_horn isCNFBody_valid (termBelow_var (by omega))
    · have he := List.mem_singleton.mp h'; subst he; exact hIHLow
  refine isCNF_cases 10 11 12 (termBelow_var (by omega)) ⟨by omega, by omega, by omega⟩
    (fun y hy => freshInCtx_of_below (N := 1) hCtx1 (by omega))
    (allFreeBelow_horn rawE0Body_valid (termBelow_var (by omega)))
    ⟨freshInCtx_of_below (N := 1) hCtx1 (by omega), freshInCtx_of_below (N := 1) hCtx1 (by omega), freshInCtx_of_below (N := 1) hCtx1 (by omega)⟩
    ⟨hornDerivable_not_free rawE0Body_valid (by simp [Term.vars]),
     hornDerivable_not_free rawE0Body_valid (by simp [Term.vars]),
     hornDerivable_not_free rawE0Body_valid (by simp [Term.vars])⟩
    ⟨by simp [Term.vars], by simp [Term.vars], by simp [Term.vars]⟩ assumeHead ?_ ?_ ?_
  · exact isRawE0_congr (termBelow_zeroO 800) (termBelow_var (by omega)) (eqSymm assumeHead) isRawE0_zero
  · haveP hLt := ltRwR (.var 10) (eqSymm (andEL assumeHead)) (consO_head_lt (.var 10) zeroO)
    haveP hIH := useIH1 hBF hFF (weakHead (weakHead assumeHead)) (termBelow_var (by omega)) hLt
    simp only [F, Form.subst, isCNF_subst (x := 0) (Or.inl (by omega)), isRawE0_subst (x := 0) (Or.inl (by omega)),
      Term.subst, ↓reduceIte] at hIH
    exact isRawE0_congr (termBelow_omegaPowO (termBelow_var (by omega))) (termBelow_var (by omega))
      (eqSymm (andEL assumeHead)) (isRawE0_omegaPow (termBelow_var (by omega)) (impE hIH (andER assumeHead)))
  · haveP hLt1 := ltRwR (.var 10) (eqSymm (andEL assumeHead)) (consO_head_lt (.var 10) (consO (.var 11) (.var 12)))
    haveP hLt2 := ltRwR (consO (.var 11) (.var 12)) (eqSymm (andEL assumeHead)) (consO_tail_lt (.var 10) (consO (.var 11) (.var 12)))
    haveP hIH1 := useIH1 hBF hFF (weakHead (weakHead assumeHead)) (termBelow_var (by omega)) hLt1
    simp only [F, Form.subst, isCNF_subst (x := 0) (Or.inl (by omega)), isRawE0_subst (x := 0) (Or.inl (by omega)),
      Term.subst, ↓reduceIte] at hIH1
    haveP hIH2 := useIH1 hBF hFF (weakHead (weakHead assumeHead))
      (termBelow_consO (termBelow_var (by omega)) (termBelow_var (by omega))) hLt2
    simp only [F, Form.subst, isCNF_subst (x := 0) (Or.inl (by omega)), isRawE0_subst (x := 0) (Or.inl (by omega)),
      Term.subst, ↓reduceIte] at hIH2
    exact isRawE0_congr (termBelow_consO (termBelow_var (by omega)) (termBelow_consO (termBelow_var (by omega)) (termBelow_var (by omega))))
      (termBelow_var (by omega)) (eqSymm (andEL assumeHead))
      (isRawE0_cons (termBelow_var (by omega)) (termBelow_consO (termBelow_var (by omega)) (termBelow_var (by omega)))
        (impE hIH1 (andEL (andER (andER assumeHead)))) (impE hIH2 (andER (andER (andER assumeHead)))))

theorem isCNF_to_raw {Γ : List Form} {a : Term} (ha : TermBelow 800 a) (h : Prov Γ (IsCNF a)) :
    Prov Γ (IsRawE0 a) := by
  have hi := inst0 (Γ := Γ) isCNF_to_raw_closed (allBoundIn_imp (isCNF_boundIn _) (isRawE0_boundIn _)) ha
  simp only [Form.subst, isCNF_subst (x := 0) (Or.inl (by omega)), isRawE0_subst (x := 0) (Or.inl (by omega)),
    Term.subst, ↓reduceIte] at hi
  exact impE hi h

theorem isCNF_cons_inv_closed :
    Derives (.all 0 (.all 1 (.imp (IsCNF (consO (.var 0) (.var 1))) (.and (IsCNF (.var 0)) (IsCNF (.var 1)))))) := by
  refine allI 0 (freshInCtx_nil _) (allI 1 (freshInCtx_nil _) (impI ?_))
  have hQ2 : AllFreeBelow 2 (.and (IsCNF (.var 0)) (IsCNF (.var 1))) :=
    allFreeBelow_and (allFreeBelow_horn isCNFBody_valid (termBelow_var (by omega)))
      (allFreeBelow_horn isCNFBody_valid (termBelow_var (by omega)))
  have hH2 : AllFreeBelow 2 (IsCNF (consO (.var 0) (.var 1))) :=
    allFreeBelow_horn isCNFBody_valid (termBelow_consO (termBelow_var (by omega)) (termBelow_var (by omega)))
  refine isCNF_cases 10 11 12 (termBelow_consO (termBelow_var (by omega)) (termBelow_var (by omega)))
    ⟨by omega, by omega, by omega⟩
    (fun y hy => freshInCtx_cons (allFreeBelow_not_mem (N := 2) hH2 (by omega)) (freshInCtx_nil _))
    (allFreeBelow_mono (by omega) hQ2)
    ⟨freshInCtx_cons (allFreeBelow_not_mem (N := 2) hH2 (by omega)) (freshInCtx_nil _),
     freshInCtx_cons (allFreeBelow_not_mem (N := 2) hH2 (by omega)) (freshInCtx_nil _),
     freshInCtx_cons (allFreeBelow_not_mem (N := 2) hH2 (by omega)) (freshInCtx_nil _)⟩
    ⟨allFreeBelow_not_mem (N := 2) hQ2 (by omega), allFreeBelow_not_mem (N := 2) hQ2 (by omega), allFreeBelow_not_mem (N := 2) hQ2 (by omega)⟩
    ⟨by simp [consO_vars, Term.vars], by simp [consO_vars, Term.vars], by simp [consO_vars, Term.vars]⟩
    assumeHead (botE (negE (consO_ne_zero (.var 0) (.var 1)) assumeHead)) ?_ ?_
  · haveP hp := consO_inj (andEL assumeHead)
    exact andI (isCNF_congr (termBelow_var (by omega)) (termBelow_var (by omega)) (eqSymm (andEL hp)) (andER assumeHead))
      (isCNF_congr (termBelow_zeroO 800) (termBelow_var (by omega)) (eqSymm (andER hp)) isCNF_zero)
  · haveP hp := consO_inj (andEL assumeHead)
    exact andI (isCNF_congr (termBelow_var (by omega)) (termBelow_var (by omega)) (eqSymm (andEL hp)) (andEL (andER (andER assumeHead))))
      (isCNF_congr (termBelow_consO (termBelow_var (by omega)) (termBelow_var (by omega))) (termBelow_var (by omega))
        (eqSymm (andER hp)) (andER (andER (andER assumeHead))))

theorem isCNF_cons_inv {Γ : List Form} {e r : Term} (he : TermBelow 800 e) (hr : TermBelow 800 r)
    (h : Prov Γ (IsCNF (consO e r))) : Prov Γ (.and (IsCNF e) (IsCNF r)) := by
  have hi := inst01 (Γ := Γ) isCNF_cons_inv_closed
    (allBoundIn_imp (isCNF_boundIn _) (allBoundIn_and (isCNF_boundIn _) (isCNF_boundIn _))) he hr
  simp only [Form.subst, form_subst_and, consO_subst,
    isCNF_subst (x := 0) (Or.inl (by omega)), isCNF_subst (x := 1) (Or.inl (by omega)),
    isCNF_subst (x := 906) (Or.inr (by omega)), isCNF_subst (x := 907) (Or.inr (by omega)),
    Term.subst, ↓reduceIte,
    show (1 : Nat) ≠ 0 by omega, show (906 : Nat) ≠ 1 by omega, show (907 : Nat) ≠ 906 by omega,
    term_subst_of_not_free e 907 _ (termBelow_not_mem he (by omega))] at hi
  exact impE hi h

theorem isCNF_cons_cons_inv_closed :
    Derives (.all 0 (.all 1 (.all 2 (.imp (IsCNF (consO (.var 0) (consO (.var 1) (.var 2))))
      (.or (.eq (.var 0) (.var 1)) (LtO (.var 1) (.var 0))))))) := by
  refine allI 0 (freshInCtx_nil _) (allI 1 (freshInCtx_nil _) (allI 2 (freshInCtx_nil _) (impI ?_)))
  have hQ3 : AllFreeBelow 3 (.or (.eq (.var 0) (.var 1)) (LtO (.var 1) (.var 0))) :=
    allFreeBelow_or (allFreeBelow_eq (termBelow_var (by omega)) (termBelow_var (by omega)))
      (allFreeBelow_horn cmpBody_valid (termBelow_pair3T (termBelow_var (by omega)) (termBelow_var (by omega)) (termBelow_zero 3)))
  have hH3 : AllFreeBelow 3 (IsCNF (consO (.var 0) (consO (.var 1) (.var 2)))) :=
    allFreeBelow_horn isCNFBody_valid (termBelow_consO (termBelow_var (by omega))
      (termBelow_consO (termBelow_var (by omega)) (termBelow_var (by omega))))
  refine isCNF_cases 10 11 12
    (termBelow_consO (termBelow_var (by omega)) (termBelow_consO (termBelow_var (by omega)) (termBelow_var (by omega))))
    ⟨by omega, by omega, by omega⟩
    (fun y hy => freshInCtx_cons (allFreeBelow_not_mem (N := 3) hH3 (by omega)) (freshInCtx_nil _))
    (allFreeBelow_mono (by omega) hQ3)
    ⟨freshInCtx_cons (allFreeBelow_not_mem (N := 3) hH3 (by omega)) (freshInCtx_nil _),
     freshInCtx_cons (allFreeBelow_not_mem (N := 3) hH3 (by omega)) (freshInCtx_nil _),
     freshInCtx_cons (allFreeBelow_not_mem (N := 3) hH3 (by omega)) (freshInCtx_nil _)⟩
    ⟨allFreeBelow_not_mem (N := 3) hQ3 (by omega), allFreeBelow_not_mem (N := 3) hQ3 (by omega), allFreeBelow_not_mem (N := 3) hQ3 (by omega)⟩
    ⟨by simp [consO_vars, Term.vars], by simp [consO_vars, Term.vars], by simp [consO_vars, Term.vars]⟩
    assumeHead (botE (negE (consO_ne_zero _ _) assumeHead)) ?_ ?_
  · exact botE (negE (consO_ne_zero (.var 1) (.var 2)) (andER (consO_inj (andEL assumeHead))))
  · haveP hp1 := consO_inj (andEL assumeHead)
    haveP hp2 := consO_inj (andER hp1)
    refine orE (andEL (andER assumeHead)) ?_ ?_
    · exact orIL (eqTrans (andEL (weakHead hp1)) (eqTrans assumeHead (eqSymm (andEL (weakHead hp2)))))
    · exact orIR (cmpO_congr (termBelow_var (by omega)) (termBelow_var (by omega)) (termBelow_zero 800)
        (termBelow_var (by omega)) (termBelow_var (by omega)) (termBelow_zero 800)
        (eqSymm (andEL (weakHead hp2))) (eqSymm (andEL (weakHead hp1))) (eqRefl .zero) assumeHead)

theorem isCNF_cons_cons_inv {Γ : List Form} {e1 e2 r : Term}
    (he1 : TermBelow 800 e1) (he2 : TermBelow 800 e2) (hr : TermBelow 800 r)
    (h : Prov Γ (IsCNF (consO e1 (consO e2 r)))) : Prov Γ (.or (.eq e1 e2) (LtO e2 e1)) := by
  have hi := inst012 (Γ := Γ) isCNF_cons_cons_inv_closed
    (allBoundIn_imp (isCNF_boundIn _) (allBoundIn_or (allBoundIn_eq _ _ _ _) (cmpO_boundIn _ _ _))) he1 he2 hr
  simp only [Form.subst, form_subst_or, consO_subst,
    isCNF_subst (x := 0) (Or.inl (by omega)), isCNF_subst (x := 1) (Or.inl (by omega)),
    isCNF_subst (x := 2) (Or.inl (by omega)), isCNF_subst (x := 906) (Or.inr (by omega)),
    isCNF_subst (x := 907) (Or.inr (by omega)), isCNF_subst (x := 908) (Or.inr (by omega)),
    cmpO_subst (x := 0) (Or.inl (by omega)), cmpO_subst (x := 1) (Or.inl (by omega)),
    cmpO_subst (x := 2) (Or.inl (by omega)), cmpO_subst (x := 906) (Or.inr (by omega)),
    cmpO_subst (x := 907) (Or.inr (by omega)), cmpO_subst (x := 908) (Or.inr (by omega)),
    Term.subst, ↓reduceIte,
    show (1 : Nat) ≠ 0 by omega, show (2 : Nat) ≠ 0 by omega, show (2 : Nat) ≠ 1 by omega,
    show (906 : Nat) ≠ 1 by omega, show (906 : Nat) ≠ 2 by omega, show (907 : Nat) ≠ 2 by omega,
    show (907 : Nat) ≠ 906 by omega, show (908 : Nat) ≠ 906 by omega, show (908 : Nat) ≠ 907 by omega,
    term_subst_of_not_free e1 907 _ (termBelow_not_mem he1 (by omega)),
    term_subst_of_not_free e1 908 _ (termBelow_not_mem he1 (by omega)),
    term_subst_of_not_free e2 908 _ (termBelow_not_mem he2 (by omega))] at hi
  exact impE hi h

theorem isCNF_one {Γ : List Form} : Prov Γ (IsCNF oneO) := isCNF_omegaPow (termBelow_zeroO 800) isCNF_zero
theorem isCNF_two {Γ : List Form} : Prov Γ (IsCNF twoO) :=
  isCNF_cons_cons (termBelow_zeroO 800) (termBelow_zeroO 800) (termBelow_zeroO 800)
    (orIL (eqRefl zeroO)) isCNF_zero isCNF_one
theorem isCNF_three {Γ : List Form} : Prov Γ (IsCNF threeO) :=
  isCNF_cons_cons (termBelow_zeroO 800) (termBelow_zeroO 800) (termBelow_oneO 800)
    (orIL (eqRefl zeroO)) isCNF_zero isCNF_two
theorem isCNF_omega {Γ : List Form} : Prov Γ (IsCNF omegaO) := isCNF_omegaPow (termBelow_oneO 800) isCNF_one
theorem isCNF_omega2 {Γ : List Form} : Prov Γ (IsCNF omega2O) := isCNF_omegaPow (termBelow_twoO 800) isCNF_two
theorem isCNF_omega3 {Γ : List Form} : Prov Γ (IsCNF omega3O) := isCNF_omegaPow (termBelow_threeO 800) isCNF_three

/-! ## 9. `AppendO` and `AddO` (CNF Ordinal Addition) -/

theorem append_eval_subst (t : Term) :
    (appendBody.eval (hornDerivable appendBody)).subst hornV t =
    .or (.ex hv0 (.eq t (pair3T zeroO (.var hv0) (.var hv0))))
        (.ex hv0 (.ex hv1 (.ex hv2 (.ex hv3
          (.and (.eq t (pair3T (consO (.var hv0) (.var hv1)) (.var hv2) (consO (.var hv0) (.var hv3))))
                (AppendO (.var hv1) (.var hv2) (.var hv3))))))) := by
  simp only [appendBody, HornBody.eval, form_subst_or, form_subst_and,
    form_subst_ex_ne (show hv0 ≠ hornV by omega), form_subst_ex_ne (show hv1 ≠ hornV by omega),
    form_subst_ex_ne (show hv2 ≠ hornV by omega), form_subst_ex_ne (show hv3 ≠ hornV by omega),
    Form.subst, Term.subst, pair3T_subst, consO_subst, ↓reduceIte,
    show hv0 ≠ hornV by omega, show hv1 ≠ hornV by omega, show hv2 ≠ hornV by omega, show hv3 ≠ hornV by omega]
  rfl

theorem appendO_congr {Γ : List Form} {a1 b1 c1 a2 b2 c2 : Term}
    (ha1 : TermBelow 800 a1) (hb1 : TermBelow 800 b1) (hc1 : TermBelow 800 c1)
    (ha2 : TermBelow 800 a2) (hb2 : TermBelow 800 b2) (hc2 : TermBelow 800 c2)
    (ha : Prov Γ (.eq a1 a2)) (hb : Prov Γ (.eq b1 b2)) (hc : Prov Γ (.eq c1 c2))
    (h : Prov Γ (AppendO a1 b1 c1)) : Prov Γ (AppendO a2 b2 c2) :=
  hornDerivable_congr appendBody_valid (termBelow_pair3T ha1 hb1 hc1) (termBelow_pair3T ha2 hb2 hc2)
    (pair3_congr ha hb hc) h

theorem appendO_zero {Γ : List Form} {b : Term} (hb : TermBelow 800 b) :
    Prov Γ (AppendO zeroO b b) := by
  refine horn_intro appendBody_valid (termBelow_pair3T (termBelow_zeroO 800) hb hb) ?_
  rw [append_eval_subst]
  refine orIL (exI hv0 b _ trivial ?_)
  simp only [Form.subst, pair3T_subst, Term.subst, ↓reduceIte,
    term_subst_of_not_free b hv0 b (termBelow_not_mem hb (by omega))]
  exact eqRefl _

theorem appendO_cons_closed :
    Derives (.all 0 (.all 1 (.all 2 (.all 3 (.imp (AppendO (.var 1) (.var 2) (.var 3))
      (AppendO (consO (.var 0) (.var 1)) (.var 2) (consO (.var 0) (.var 3)))))))) := by
  refine allI 0 (freshInCtx_nil _) (allI 1 (freshInCtx_nil _) (allI 2 (freshInCtx_nil _) (allI 3 (freshInCtx_nil _) (impI ?_))))
  refine horn_intro appendBody_valid (termBelow_pair3T
    (termBelow_consO (termBelow_var (by omega)) (termBelow_var (by omega)))
    (termBelow_var (by omega)) (termBelow_consO (termBelow_var (by omega)) (termBelow_var (by omega)))) ?_
  rw [append_eval_subst]
  have hBi : ∀ a b c d : Term, AllBoundIn 800 906
      (.and (.eq (pair3T (consO (.var 0) (.var 1)) (.var 2) (consO (.var 0) (.var 3)))
                 (pair3T (consO a b) c (consO a d))) (AppendO b c d)) := fun _ _ _ _ =>
    allBoundIn_and (allBoundIn_eq _ _ _ _) (appendO_boundIn _ _ _)
  refine orIR ?_
  refine exI hv0 (.var 0) _ (safe_of_boundIn_below (allBoundIn_ex (by omega) (by omega)
    (allBoundIn_ex (by omega) (by omega) (allBoundIn_ex (by omega) (by omega) (hBi _ _ _ _)))) (termBelow_var (by omega))) ?_
  simp only [form_subst_ex_ne (show hv1 ≠ hv0 by omega), form_subst_ex_ne (show hv2 ≠ hv0 by omega),
    form_subst_ex_ne (show hv3 ≠ hv0 by omega), form_subst_and, Form.subst, pair3T_subst, consO_subst,
    appendO_subst (x := hv0) (Or.inl (by omega)), Term.subst, ↓reduceIte,
    show (0 : Nat) ≠ hv0 by omega, show (1 : Nat) ≠ hv0 by omega, show (2 : Nat) ≠ hv0 by omega, show (3 : Nat) ≠ hv0 by omega,
    show hv1 ≠ hv0 by omega, show hv2 ≠ hv0 by omega, show hv3 ≠ hv0 by omega]
  refine exI hv1 (.var 1) _ (safe_of_boundIn_below (allBoundIn_ex (by omega) (by omega)
    (allBoundIn_ex (by omega) (by omega) (hBi _ _ _ _))) (termBelow_var (by omega))) ?_
  simp only [form_subst_ex_ne (show hv2 ≠ hv1 by omega), form_subst_ex_ne (show hv3 ≠ hv1 by omega),
    form_subst_and, Form.subst, pair3T_subst, consO_subst, appendO_subst (x := hv1) (Or.inl (by omega)), Term.subst, ↓reduceIte,
    show (0 : Nat) ≠ hv1 by omega, show (1 : Nat) ≠ hv1 by omega, show (2 : Nat) ≠ hv1 by omega, show (3 : Nat) ≠ hv1 by omega,
    show hv2 ≠ hv1 by omega, show hv3 ≠ hv1 by omega]
  refine exI hv2 (.var 2) _ (safe_of_boundIn_below (allBoundIn_ex (by omega) (by omega) (hBi _ _ _ _)) (termBelow_var (by omega))) ?_
  simp only [form_subst_ex_ne (show hv3 ≠ hv2 by omega), form_subst_and, Form.subst, pair3T_subst, consO_subst,
    appendO_subst (x := hv2) (Or.inl (by omega)), Term.subst, ↓reduceIte,
    show (0 : Nat) ≠ hv2 by omega, show (1 : Nat) ≠ hv2 by omega, show (2 : Nat) ≠ hv2 by omega, show (3 : Nat) ≠ hv2 by omega,
    show hv3 ≠ hv2 by omega]
  refine exI hv3 (.var 3) _ (safe_of_boundIn_below (hBi _ _ _ _) (termBelow_var (by omega))) ?_
  simp only [form_subst_and, Form.subst, pair3T_subst, consO_subst, appendO_subst (x := hv3) (Or.inl (by omega)), Term.subst, ↓reduceIte,
    show (0 : Nat) ≠ hv3 by omega, show (1 : Nat) ≠ hv3 by omega, show (2 : Nat) ≠ hv3 by omega, show (3 : Nat) ≠ hv3 by omega]
  exact andI (eqRefl _) assumeHead

theorem appendO_cons {Γ : List Form} {e r b c : Term}
    (he : TermBelow 800 e) (hr : TermBelow 800 r) (hb : TermBelow 800 b) (hc : TermBelow 800 c)
    (h : Prov Γ (AppendO r b c)) : Prov Γ (AppendO (consO e r) b (consO e c)) := by
  have hi := inst0123 (Γ := Γ) appendO_cons_closed (allBoundIn_imp (appendO_boundIn _ _ _) (appendO_boundIn _ _ _)) he hr hb hc
  simp only [Form.subst, consO_subst,
    appendO_subst (x := 0) (Or.inl (by omega)), appendO_subst (x := 1) (Or.inl (by omega)),
    appendO_subst (x := 2) (Or.inl (by omega)), appendO_subst (x := 3) (Or.inl (by omega)),
    appendO_subst (x := 906) (Or.inr (by omega)), appendO_subst (x := 907) (Or.inr (by omega)),
    appendO_subst (x := 908) (Or.inr (by omega)), appendO_subst (x := 909) (Or.inr (by omega)),
    Term.subst, ↓reduceIte,
    show (1 : Nat) ≠ 0 by omega, show (2 : Nat) ≠ 0 by omega, show (3 : Nat) ≠ 0 by omega,
    show (2 : Nat) ≠ 1 by omega, show (3 : Nat) ≠ 1 by omega, show (3 : Nat) ≠ 2 by omega,
    show (906 : Nat) ≠ 1 by omega, show (906 : Nat) ≠ 2 by omega, show (906 : Nat) ≠ 3 by omega,
    show (907 : Nat) ≠ 2 by omega, show (907 : Nat) ≠ 3 by omega, show (908 : Nat) ≠ 3 by omega,
    show (907 : Nat) ≠ 906 by omega, show (908 : Nat) ≠ 906 by omega, show (909 : Nat) ≠ 906 by omega,
    show (908 : Nat) ≠ 907 by omega, show (909 : Nat) ≠ 907 by omega, show (909 : Nat) ≠ 908 by omega,
    term_subst_of_not_free e 907 _ (termBelow_not_mem he (by omega)),
    term_subst_of_not_free e 908 _ (termBelow_not_mem he (by omega)),
    term_subst_of_not_free e 909 _ (termBelow_not_mem he (by omega)),
    term_subst_of_not_free r 908 _ (termBelow_not_mem hr (by omega)),
    term_subst_of_not_free r 909 _ (termBelow_not_mem hr (by omega)),
    term_subst_of_not_free b 909 _ (termBelow_not_mem hb (by omega))] at hi
  exact impE hi h

theorem appendO_cases {Γ : List Form} {a b c : Term} {q : Form} (v1 v2 v3 : Nat)
    (ha : TermBelow 800 a) (hb : TermBelow 800 b) (hc : TermBelow 800 c)
    (hvlt : v1 < v2 ∧ v2 < v3 ∧ v3 < 800)
    (hΓLow : ∀ y, 800 ≤ y → FreshInCtx y Γ) (hqLow : AllFreeBelow 800 q)
    (hvΓ : FreshInCtx v1 Γ ∧ FreshInCtx v2 Γ ∧ FreshInCtx v3 Γ)
    (hvq : v1 ∉ q.freeVars ∧ v2 ∉ q.freeVars ∧ v3 ∉ q.freeVars)
    (hva : v1 ∉ a.vars ∧ v2 ∉ a.vars ∧ v3 ∉ a.vars)
    (hvb : v1 ∉ b.vars ∧ v2 ∉ b.vars ∧ v3 ∉ b.vars)
    (hvc : v1 ∉ c.vars ∧ v2 ∉ c.vars ∧ v3 ∉ c.vars)
    (h : Prov Γ (AppendO a b c))
    (hZero : Prov (.and (.eq a zeroO) (.eq c b) :: Γ) q)
    (hCons : Prov (.and (.eq a (consO (.var v1) (.var v2)))
                   (.and (.eq c (consO (.var v1) (.var v3))) (AppendO (.var v2) b (.var v3))) :: Γ) q) :
    Prov Γ q := by
  have he := horn_elim appendBody_valid (termBelow_pair3T ha hb hc) h
  rw [append_eval_subst] at he
  refine orE he ?_ ?_
  · refine exE hv0 (freshInCtx_cons (not_mem_freeVars_ex_self hv0 _) (hΓLow hv0 (by omega)))
      (allFreeBelow_not_mem hqLow (by omega)) assumeHead ?_
    haveP hp := pair3_inj assumeHead
    exact cut (andI (andEL (andEL hp)) (eqTrans (andER hp) (eqSymm (andER (andEL hp)))))
      (weakSub (fun f hf => by rcases List.mem_cons.mp hf with rfl | hm; exact List.mem_cons_self; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hm))) hZero)
  · refine exE4 hv0 hv1 hv2 hv3
      (freshInCtx_cons (not_mem_freeVars_ex_self hv0 _) (hΓLow hv0 (by omega)))
      (freshInCtx_cons (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex_self hv1 _))) (hΓLow hv1 (by omega)))
      (freshInCtx_cons (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex_self hv2 _))))) (hΓLow hv2 (by omega)))
      (freshInCtx_cons (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex_self hv3 _))))))) (hΓLow hv3 (by omega)))
      (allFreeBelow_not_mem hqLow (by omega)) (allFreeBelow_not_mem hqLow (by omega))
      (allFreeBelow_not_mem hqLow (by omega)) (allFreeBelow_not_mem hqLow (by omega)) assumeHead ?_
    haveP hp := pair3_inj (andEL assumeHead)
    -- Rewrite hv2 to b in AppendO hv1 hv2 hv3, then clone hv0, hv1, hv3 into v1, v2, v3!
    haveP hAppB : AppendO (.var hv1) b (.var hv3) := by
      have hSub := eqSubstCtx (Γ := _) hv2 (.var hv2) b (AppendO (.var hv1) (.var hv2) (.var hv3))
        (safe_self hv2 _) (safe_of_boundIn_below (appendO_boundIn _ _ _) hb) (eqSymm (andER (andEL hp)))
        (by rw [form_subst_self]; exact andER assumeHead)
      simpa only [appendO_subst (x := hv2) (Or.inl (by omega)), Term.subst, ↓reduceIte,
        show hv1 ≠ hv2 by omega, show hv3 ≠ hv2 by omega] using hSub
    haveP hEx := exI_self hv0 _ (exI_self hv1 _ (exI_self hv3 _ (andI (andEL (andEL hp)) (andI (andER hp) hAppB))))
    have hPnf : ∀ v, v < 800 → v ∉ a.vars → v ∉ b.vars → v ∉ c.vars →
        v ∉ (Form.and (.eq a (consO (.var hv0) (.var hv1)))
              (.and (.eq c (consO (.var hv0) (.var hv3))) (AppendO (.var hv1) b (.var hv3)))).freeVars := fun v hv ha' hb' hc' =>
      not_mem_freeVars_and (by simp [Form.freeVars, consO_vars, Term.vars]; exact ⟨ha', by omega, by omega⟩)
        (not_mem_freeVars_and (by simp [Form.freeVars, consO_vars, Term.vars]; exact ⟨hc', by omega, by omega⟩)
          (hornDerivable_not_free appendBody_valid (by simp [pair3T_vars, Term.vars]; exact ⟨by omega, hb', by omega⟩)))
    have hBodyOut : ∀ v, v < 800 → v ∉ a.vars → v ∉ b.vars → v ∉ c.vars →
        v ∉ (Form.and (.eq (pair3T a b c) (pair3T (consO (.var hv0) (.var hv1)) (.var hv2) (consO (.var hv0) (.var hv3))))
              (AppendO (.var hv1) (.var hv2) (.var hv3))).freeVars := fun v hv ha' hb' hc' =>
      not_mem_freeVars_and (by simp [Form.freeVars, pair3T_vars, consO_vars, Term.vars]; exact ⟨⟨ha', hb', hc'⟩, ⟨by omega, by omega⟩, by omega, by omega, by omega⟩)
        (hornDerivable_not_free appendBody_valid (by simp [pair3T_vars, Term.vars]; omega))
    -- Wait: hv0, hv1, hv3 are free in the head context! Better: drop head via `cut hEx` BEFORE exE3_as!
    refine cut hEx (weakSub (fun f hf => by rcases List.mem_cons.mp hf with rfl | hm; exact List.mem_cons_self; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hm)) ?_)
    -- Wait: after weakSub we are in `[hEx, or_branch, Γ]` where hv0..hv3 are ALL FRESH!
    refine exE3_as hv0 hv1 hv3 v1 v2 v3 assumeHead ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
      (allBoundIn_and (allBoundIn_eq _ _ _ _) (allBoundIn_and (allBoundIn_eq _ _ _ _) (appendO_boundIn _ _ _)))
      hvlt
      ⟨freshInCtx_cons (not_mem_freeVars_ex_self hv0 _) (freshInCtx_cons (not_mem_freeVars_ex_self hv0 _) (hΓLow hv0 (by omega))),
       freshInCtx_cons (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex_self hv1 _))) (freshInCtx_cons (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex_self hv1 _))) (hΓLow hv1 (by omega))),
       freshInCtx_cons (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex_self hv3 _)))))
         (freshInCtx_cons (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex_self hv3 _))))))) (hΓLow hv3 (by omega)))⟩
      ⟨allFreeBelow_not_mem hqLow (by omega), allFreeBelow_not_mem hqLow (by omega), allFreeBelow_not_mem hqLow (by omega)⟩
      ⟨freshInCtx_cons (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (hPnf v1 (by omega) hva.1 hvb.1 hvc.1)))))))
         (freshInCtx_cons (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (hBodyOut v1 (by omega) hva.1 hvb.1 hvc.1))))))))) hvΓ.1),
       freshInCtx_cons (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (hPnf v2 (by omega) hva.2.1 hvb.2.1 hvc.2.1)))))))
         (freshInCtx_cons (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (hBodyOut v2 (by omega) hva.2.1 hvb.2.1 hvc.2.1))))))))) hvΓ.2.1),
       freshInCtx_cons (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (hPnf v3 (by omega) hva.2.2 hvb.2.2 hvc.2.2)))))))
         (freshInCtx_cons (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (hBodyOut v3 (by omega) hva.2.2 hvb.2.2 hvc.2.2))))))))) hvΓ.2.2)⟩
      hvq ⟨hPnf v1 (by omega) hva.1 hvb.1 hvc.1, hPnf v2 (by omega) hva.2.1 hvb.2.1 hvc.2.1, hPnf v3 (by omega) hva.2.2 hvb.2.2 hvc.2.2⟩ ?_
    simp only [form_subst_and, Form.subst, consO_subst,
      appendO_subst (x := hv0) (Or.inl (by omega)), appendO_subst (x := hv1) (Or.inl (by omega)),
      appendO_subst (x := hv3) (Or.inl (by omega)), Term.subst, ↓reduceIte,
      show hv1 ≠ hv0 by omega, show hv3 ≠ hv0 by omega, show hv3 ≠ hv1 by omega,
      show v1 ≠ hv1 by omega, show v1 ≠ hv3 by omega, show v2 ≠ hv3 by omega,
      term_subst_of_not_free a hv0 _ (termBelow_not_mem ha (by omega)),
      term_subst_of_not_free a hv1 _ (termBelow_not_mem ha (by omega)),
      term_subst_of_not_free a hv3 _ (termBelow_not_mem ha (by omega)),
      term_subst_of_not_free b hv0 _ (termBelow_not_mem hb (by omega)),
      term_subst_of_not_free b hv1 _ (termBelow_not_mem hb (by omega)),
      term_subst_of_not_free b hv3 _ (termBelow_not_mem hb (by omega)),
      term_subst_of_not_free c hv0 _ (termBelow_not_mem hc (by omega)),
      term_subst_of_not_free c hv1 _ (termBelow_not_mem hc (by omega)),
      term_subst_of_not_free c hv3 _ (termBelow_not_mem hc (by omega))]
    exact weakSub (fun f hf => by rcases List.mem_cons.mp hf with rfl | hm; exact List.mem_cons_self; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hm))) hCons

theorem appendO_total_closed :
    Derives (.all 0 (.all 1 (.imp (IsRawE0 (.var 0)) (.ex hv0 (AppendO (.var 0) (.var 1) (.var hv0)))))) := by
  let F := Form.all 700 (.imp (IsRawE0 (.var 0)) (.ex hv0 (AppendO (.var 0) (.var 700) (.var hv0))))
  have hBF : ValidIndBound F := validIndBound_all ⟨by omega, by omega⟩
    (validIndBound_of_boundIn (allBoundIn_imp (isRawE0_boundIn _) (allBoundIn_ex (by omega) (by omega) (appendO_boundIn _ _ _))))
  have hF1 : AllFreeBelow 1 F := allFreeBelow_all fun z hz => by
    simp only [Form.freeVars, List.mem_append, Form.ex, List.mem_filter, bne_iff_ne, ne_eq] at hz
    rcases hz with h1 | ⟨h2, hne⟩
    · have := hornDerivable_freeVars rawE0Body_valid _ z h1; simp [Term.vars] at this; omega
    · have := (pair3T_vars _ _ _ z).mp (hornDerivable_freeVars appendBody_valid _ z h2)
      simp only [Term.vars, List.mem_singleton] at this; rcases this with rfl | rfl | rfl <;> omega
  have hMain : Derives (.all 0 F) := by
    refine strongInd1 hBF ?_
    have hIHLow := allFreeBelow_IH1 hF1
    refine allI 700 (freshInCtx_cons (allFreeBelow_not_mem (N := 1) hIHLow (by omega)) (freshInCtx_nil _)) (impI ?_)
    have hQnf : ∀ v, (1 ≤ v ∧ v < 700) ∨ 800 ≤ v → v ∉ (Form.ex hv0 (AppendO (.var 0) (.var 700) (.var hv0))).freeVars := fun v hv =>
      if h : v = hv0 then h ▸ not_mem_freeVars_ex_self hv0 _
      else not_mem_freeVars_ex (Or.inr (hornDerivable_not_free appendBody_valid (by simp [pair3T_vars, Term.vars]; omega)))
    refine isRawE0_cases 10 11 (termBelow_var (by omega)) (by omega) (by omega) (by omega)
      (fun y hy => freshInCtx_cons (hornDerivable_not_free rawE0Body_valid (by simp [Term.vars]; omega))
        (freshInCtx_cons (allFreeBelow_not_mem (N := 1) hIHLow (by omega)) (freshInCtx_nil _)))
      (allFreeBelow_ex fun z hz => by
        have := (pair3T_vars _ _ _ z).mp (hornDerivable_freeVars appendBody_valid _ z hz)
        simp only [Term.vars, List.mem_singleton] at this; rcases this with rfl | rfl | rfl <;> omega)
      (freshInCtx_cons (hornDerivable_not_free rawE0Body_valid (by simp [Term.vars]))
        (freshInCtx_cons (allFreeBelow_not_mem (N := 1) hIHLow (by omega)) (freshInCtx_nil _)))
      (freshInCtx_cons (hornDerivable_not_free rawE0Body_valid (by simp [Term.vars]))
        (freshInCtx_cons (allFreeBelow_not_mem (N := 1) hIHLow (by omega)) (freshInCtx_nil _)))
      (hQnf 10 (Or.inl (by omega))) (hQnf 11 (Or.inl (by omega)))
      (by simp [Term.vars]) (by simp [Term.vars]) assumeHead ?_ ?_
    · refine exI hv0 (.var 700) _ (safe_of_boundIn_below (appendO_boundIn _ _ _) (termBelow_var (by omega))) ?_
      simp only [appendO_subst (x := hv0) (Or.inl (by omega)), Term.subst, ↓reduceIte,
        show (0 : Nat) ≠ hv0 by omega, show (700 : Nat) ≠ hv0 by omega]
      exact appendO_congr (termBelow_zeroO 800) (termBelow_var (by omega)) (termBelow_var (by omega))
        (termBelow_var (by omega)) (termBelow_var (by omega)) (termBelow_var (by omega))
        (eqSymm assumeHead) (eqRefl _) (eqRefl _) (appendO_zero (termBelow_var (by omega)))
    · haveP hLt := ltRwR (.var 11) (eqSymm (andEL assumeHead)) (consO_tail_lt (.var 10) (.var 11))
      haveP hIH := useIH1 hBF (allFreeBelow_mono (by omega) hF1) (weakHead (weakHead assumeHead)) (termBelow_var (by omega)) hLt
      simp only [F, Form.subst, form_subst_ex_ne (show hv0 ≠ 0 by omega),
        isRawE0_subst (x := 0) (Or.inl (by omega)), appendO_subst (x := 0) (Or.inl (by omega)),
        Term.subst, ↓reduceIte, show (700 : Nat) ≠ 0 by omega, show hv0 ≠ 0 by omega] at hIH
      haveP hExT := impE (allE_self 700 _ hIH) (andER (andER assumeHead))
      refine exE_as hv0 12 hExT (appendO_boundIn _ _ _) (by omega)
        (freshInCtx_cons (not_mem_freeVars_and (by simp [Form.freeVars, consO_vars, Term.vars])
            (not_mem_freeVars_and (hornDerivable_not_free rawE0Body_valid (by simp [Term.vars]))
              (hornDerivable_not_free rawE0Body_valid (by simp [Term.vars]))))
          (freshInCtx_cons (hornDerivable_not_free rawE0Body_valid (by simp [Term.vars]))
            (freshInCtx_cons (allFreeBelow_not_mem (N := 1) hIHLow (by omega)) (freshInCtx_nil _))))
        (not_mem_freeVars_ex_self hv0 _)
        (freshInCtx_cons (not_mem_freeVars_and (by simp [Form.freeVars, consO_vars, Term.vars])
            (not_mem_freeVars_and (hornDerivable_not_free rawE0Body_valid (by simp [Term.vars]))
              (hornDerivable_not_free rawE0Body_valid (by simp [Term.vars]))))
          (freshInCtx_cons (hornDerivable_not_free rawE0Body_valid (by simp [Term.vars]))
            (freshInCtx_cons (allFreeBelow_not_mem (N := 1) hIHLow (by omega)) (freshInCtx_nil _))))
        (hQnf 12 (Or.inl (by omega)))
        (hornDerivable_not_free appendBody_valid (by simp [pair3T_vars, Term.vars])) ?_
      simp only [appendO_subst (x := hv0) (Or.inl (by omega)), Term.subst, ↓reduceIte,
        show (11 : Nat) ≠ hv0 by omega, show (700 : Nat) ≠ hv0 by omega]
      refine exI hv0 (consO (.var 10) (.var 12)) _
        (safe_of_boundIn_below (appendO_boundIn _ _ _) (termBelow_consO (termBelow_var (by omega)) (termBelow_var (by omega)))) ?_
      simp only [appendO_subst (x := hv0) (Or.inl (by omega)), Term.subst, ↓reduceIte,
        show (0 : Nat) ≠ hv0 by omega, show (700 : Nat) ≠ hv0 by omega]
      exact appendO_congr (termBelow_consO (termBelow_var (by omega)) (termBelow_var (by omega)))
        (termBelow_var (by omega)) (termBelow_consO (termBelow_var (by omega)) (termBelow_var (by omega)))
        (termBelow_var (by omega)) (termBelow_var (by omega)) (termBelow_consO (termBelow_var (by omega)) (termBelow_var (by omega)))
        (eqSymm (andEL (weakHead assumeHead))) (eqRefl _) (eqRefl _)
        (appendO_cons (termBelow_var (by omega)) (termBelow_var (by omega)) (termBelow_var (by omega)) (termBelow_var (by omega)) assumeHead)
  refine allI 0 (freshInCtx_nil _) (allI 1 (freshInCtx_nil _) ?_)
  have h1 := allE 700 (.var 1) _ (safe_of_boundIn_below (allBoundIn_imp (isRawE0_boundIn _)
    (allBoundIn_ex (by omega) (by omega) (appendO_boundIn _ _ _))) (termBelow_var (by omega)))
    (allE_self 0 _ (ofDerives (Γ := []) hMain))
  simp only [Form.subst, form_subst_ex_ne (show hv0 ≠ 700 by omega),
    isRawE0_subst (x := 700) (Or.inl (by omega)), appendO_subst (x := 700) (Or.inl (by omega)),
    Term.subst, ↓reduceIte, show (0 : Nat) ≠ 700 by omega, show hv0 ≠ 700 by omega] at h1
  exact h1

theorem appendO_total {Γ : List Form} {a b : Term} (ha : TermBelow 800 a) (hb : TermBelow 800 b)
    (h : Prov Γ (IsRawE0 a)) : Prov Γ (.ex hv0 (AppendO a b (.var hv0))) := by
  have hi := inst01 (Γ := Γ) appendO_total_closed
    (allBoundIn_imp (isRawE0_boundIn _) (allBoundIn_ex (by omega) (by omega) (appendO_boundIn _ _ _))) ha hb
  simp only [Form.subst, form_subst_ex_ne (show hv0 ≠ 0 by omega), form_subst_ex_ne (show hv0 ≠ 1 by omega),
    form_subst_ex_ne (show hv0 ≠ 906 by omega), form_subst_ex_ne (show hv0 ≠ 907 by omega),
    isRawE0_subst (x := 0) (Or.inl (by omega)), isRawE0_subst (x := 1) (Or.inl (by omega)),
    isRawE0_subst (x := 906) (Or.inr (by omega)), isRawE0_subst (x := 907) (Or.inr (by omega)),
    appendO_subst (x := 0) (Or.inl (by omega)), appendO_subst (x := 1) (Or.inl (by omega)),
    appendO_subst (x := 906) (Or.inr (by omega)), appendO_subst (x := 907) (Or.inr (by omega)),
    Term.subst, ↓reduceIte, show (1 : Nat) ≠ 0 by omega, show (906 : Nat) ≠ 1 by omega, show (907 : Nat) ≠ 906 by omega,
    show hv0 ≠ 0 by omega, show hv0 ≠ 1 by omega, show hv0 ≠ 906 by omega, show hv0 ≠ 907 by omega,
    term_subst_of_not_free a 907 _ (termBelow_not_mem ha (by omega))] at hi
  exact impE hi h

theorem appendO_unique_closed :
    Derives (.all 0 (.all 1 (.all 2 (.all 3 (.imp (AppendO (.var 0) (.var 1) (.var 2))
      (.imp (AppendO (.var 0) (.var 1) (.var 3)) (.eq (.var 2) (.var 3)))))))) := by
  let F := Form.all 700 (.all 701 (.all 702 (.imp (AppendO (.var 0) (.var 700) (.var 701))
    (.imp (AppendO (.var 0) (.var 700) (.var 702)) (.eq (.var 701) (.var 702))))))
  have hBF : ValidIndBound F := validIndBound_all ⟨by omega, by omega⟩ (validIndBound_all ⟨by omega, by omega⟩
    (validIndBound_all ⟨by omega, by omega⟩ (validIndBound_of_boundIn
      (allBoundIn_imp (appendO_boundIn _ _ _) (allBoundIn_imp (appendO_boundIn _ _ _) (allBoundIn_eq _ _ _ _))))))
  have hF1 : AllFreeBelow 1 F := allFreeBelow_all fun z hz => by
    simp only [Form.freeVars, List.mem_filter, List.mem_append, bne_iff_ne, ne_eq] at hz
    rcases hz with ⟨⟨h1 | (h2 | h3), hne702⟩, hne701⟩
    · have := (pair3T_vars _ _ _ z).mp (hornDerivable_freeVars appendBody_valid _ z h1)
      simp only [Term.vars, List.mem_singleton] at this; omega
    · have := (pair3T_vars _ _ _ z).mp (hornDerivable_freeVars appendBody_valid _ z h2)
      simp only [Term.vars, List.mem_singleton] at this; omega
    · simp only [Term.vars, List.mem_singleton] at h3; rcases h3 with rfl | rfl; exact absurd rfl hne701; exact absurd rfl hne702
  have hMain : Derives (.all 0 F) := by
    refine strongInd1 hBF ?_
    have hIHLow := allFreeBelow_IH1 hF1
    refine allI 700 (freshInCtx_cons (allFreeBelow_not_mem (N := 1) hIHLow (by omega)) (freshInCtx_nil _))
      (allI 701 (freshInCtx_cons (allFreeBelow_not_mem (N := 1) hIHLow (by omega)) (freshInCtx_nil _))
      (allI 702 (freshInCtx_cons (allFreeBelow_not_mem (N := 1) hIHLow (by omega)) (freshInCtx_nil _)) (impI (impI ?_))))
    have hCtx : ∀ f ∈ [AppendO (.var 0) (.var 700) (.var 702), AppendO (.var 0) (.var 700) (.var 701),
        .all 790 (.imp (.lt (.var 790) (.var 0)) (F.subst 0 (.var 790)))],
        ∀ v, (1 ≤ v ∧ v < 700) ∨ 800 ≤ v → v ∉ f.freeVars := by
      intro f hf v hv; rcases List.mem_cons.mp hf with rfl | h1
      · exact hornDerivable_not_free appendBody_valid (by simp [pair3T_vars, Term.vars]; omega)
      · rcases List.mem_cons.mp h1 with rfl | h2
        · exact hornDerivable_not_free appendBody_valid (by simp [pair3T_vars, Term.vars]; omega)
        · have he := List.mem_singleton.mp h2; subst he; exact allFreeBelow_not_mem (N := 1) hIHLow (by omega)
    have hQeq : ∀ v, (1 ≤ v ∧ v < 700) ∨ 800 ≤ v → v ∉ (Form.eq (.var 701) (.var 702)).freeVars := fun v hv => by
      simp [Form.freeVars, Term.vars]; omega
    have hQlow : AllFreeBelow 800 (.eq (.var 701) (.var 702)) := allFreeBelow_eq (termBelow_var (by omega)) (termBelow_var (by omega))
    refine appendO_cases 10 11 12 (termBelow_var (by omega)) (termBelow_var (by omega)) (termBelow_var (by omega))
      ⟨by omega, by omega, by omega⟩ (fun y hy f hf => hCtx f hf y (Or.inr hy)) hQlow
      ⟨fun f hf => hCtx f hf 10 (Or.inl (by omega)), fun f hf => hCtx f hf 11 (Or.inl (by omega)), fun f hf => hCtx f hf 12 (Or.inl (by omega))⟩
      ⟨hQeq 10 (Or.inl (by omega)), hQeq 11 (Or.inl (by omega)), hQeq 12 (Or.inl (by omega))⟩
      ⟨by simp [Term.vars], by simp [Term.vars], by simp [Term.vars]⟩
      ⟨by simp [Term.vars], by simp [Term.vars], by simp [Term.vars]⟩
      ⟨by simp [Term.vars], by simp [Term.vars], by simp [Term.vars]⟩ (weakHead assumeHead) ?_ ?_
    · refine appendO_cases 20 21 22 (termBelow_var (by omega)) (termBelow_var (by omega)) (termBelow_var (by omega))
        ⟨by omega, by omega, by omega⟩
        (fun y hy => freshInCtx_cons (by simp [Form.and, Form.freeVars, Term.vars]; omega) (fun f hf => hCtx f hf y (Or.inr hy))) hQlow
        ⟨freshInCtx_cons (by simp [Form.and, Form.freeVars, Term.vars]) (fun f hf => hCtx f hf 20 (Or.inl (by omega))),
         freshInCtx_cons (by simp [Form.and, Form.freeVars, Term.vars]) (fun f hf => hCtx f hf 21 (Or.inl (by omega))),
         freshInCtx_cons (by simp [Form.and, Form.freeVars, Term.vars]) (fun f hf => hCtx f hf 22 (Or.inl (by omega)))⟩
        ⟨hQeq 20 (Or.inl (by omega)), hQeq 21 (Or.inl (by omega)), hQeq 22 (Or.inl (by omega))⟩
        ⟨by simp [Term.vars], by simp [Term.vars], by simp [Term.vars]⟩
        ⟨by simp [Term.vars], by simp [Term.vars], by simp [Term.vars]⟩
        ⟨by simp [Term.vars], by simp [Term.vars], by simp [Term.vars]⟩ (weakHead assumeHead)
        (eqTrans (andER (weakHead assumeHead)) (eqSymm (andER assumeHead)))
        (botE (negE (consO_ne_zero (.var 20) (.var 21)) (eqTrans (eqSymm (andEL assumeHead)) (andEL (weakHead assumeHead)))))
    · have hC2nf : ∀ v, (20 ≤ v ∧ v < 700) ∨ 800 ≤ v →
          v ∉ (Form.and (.eq (.var 0) (consO (.var 10) (.var 11)))
                (.and (.eq (.var 701) (consO (.var 10) (.var 12))) (AppendO (.var 11) (.var 700) (.var 12)))).freeVars := fun v hv =>
        not_mem_freeVars_and (by simp [Form.freeVars, consO_vars, Term.vars]; omega)
          (not_mem_freeVars_and (by simp [Form.freeVars, consO_vars, Term.vars]; omega)
            (hornDerivable_not_free appendBody_valid (by simp [pair3T_vars, Term.vars]; omega)))
      refine appendO_cases 20 21 22 (termBelow_var (by omega)) (termBelow_var (by omega)) (termBelow_var (by omega))
        ⟨by omega, by omega, by omega⟩
        (fun y hy => freshInCtx_cons (hC2nf y (Or.inr hy)) (fun f hf => hCtx f hf y (Or.inr hy))) hQlow
        ⟨freshInCtx_cons (hC2nf 20 (Or.inl (by omega))) (fun f hf => hCtx f hf 20 (Or.inl (by omega))),
         freshInCtx_cons (hC2nf 21 (Or.inl (by omega))) (fun f hf => hCtx f hf 21 (Or.inl (by omega))),
         freshInCtx_cons (hC2nf 22 (Or.inl (by omega))) (fun f hf => hCtx f hf 22 (Or.inl (by omega)))⟩
        ⟨hQeq 20 (Or.inl (by omega)), hQeq 21 (Or.inl (by omega)), hQeq 22 (Or.inl (by omega))⟩
        ⟨by simp [Term.vars], by simp [Term.vars], by simp [Term.vars]⟩
        ⟨by simp [Term.vars], by simp [Term.vars], by simp [Term.vars]⟩
        ⟨by simp [Term.vars], by simp [Term.vars], by simp [Term.vars]⟩ (weakHead assumeHead)
        (botE (negE (consO_ne_zero (.var 10) (.var 11)) (eqTrans (eqSymm (andEL (weakHead assumeHead))) (andEL assumeHead)))) ?_
      haveP hEqA := consO_inj (eqTrans (eqSymm (andEL assumeHead)) (andEL (weakHead assumeHead)))
      haveP hLt := ltRwR (.var 11) (eqSymm (andEL (weakHead assumeHead))) (consO_tail_lt (.var 10) (.var 11))
      haveP hIH := useIH1 hBF (allFreeBelow_mono (by omega) hF1) (weakHead (weakHead (weakHead (weakHead assumeHead)))) (termBelow_var (by omega)) hLt
      simp only [F, Form.subst, appendO_subst (x := 0) (Or.inl (by omega)), Term.subst, ↓reduceIte,
        show (700 : Nat) ≠ 0 by omega, show (701 : Nat) ≠ 0 by omega, show (702 : Nat) ≠ 0 by omega] at hIH
      haveP hIH1 := allE 701 (.var 12) _ (validIndBound_safe_below (validIndBound_all ⟨by omega, by omega⟩
        (validIndBound_of_boundIn (allBoundIn_imp (appendO_boundIn _ _ _) (allBoundIn_imp (appendO_boundIn _ _ _) (allBoundIn_eq _ _ _ _)))))
        (termBelow_var (by omega))) (allE_self 700 _ hIH)
      simp only [Form.subst, appendO_subst (x := 701) (Or.inl (by omega)), Term.subst, ↓reduceIte,
        show (702 : Nat) ≠ 701 by omega, show (11 : Nat) ≠ 701 by omega, show (700 : Nat) ≠ 701 by omega] at hIH1
      haveP hIH2 := allE 702 (.var 22) _ (safe_of_boundIn_below (allBoundIn_imp (appendO_boundIn _ _ _)
        (allBoundIn_imp (appendO_boundIn _ _ _) (allBoundIn_eq _ _ _ _))) (termBelow_var (by omega))) hIH1
      simp only [Form.subst, appendO_subst (x := 702) (Or.inl (by omega)), Term.subst, ↓reduceIte,
        show (11 : Nat) ≠ 702 by omega, show (700 : Nat) ≠ 702 by omega, show (12 : Nat) ≠ 702 by omega] at hIH2
      haveP hApp2 := appendO_congr (termBelow_var (by omega)) (termBelow_var (by omega)) (termBelow_var (by omega))
        (termBelow_var (by omega)) (termBelow_var (by omega)) (termBelow_var (by omega))
        (andER hEqA) (eqRefl _) (eqRefl _) (andER (andER assumeHead))
      haveP h12_22 := impE (impE hIH2 (andER (andER (weakHead assumeHead)))) hApp2
      exact eqTrans (andEL (andER (weakHead assumeHead))) (eqTrans (consO_congr (eqSymm (andEL hEqA)) h12_22) (eqSymm (andEL (andER assumeHead))))
  refine allI 0 (freshInCtx_nil _) (allI 1 (freshInCtx_nil _) (allI 2 (freshInCtx_nil _) (allI 3 (freshInCtx_nil _) ?_)))
  have h1 := allE 700 (.var 1) _ (validIndBound_safe_below (validIndBound_all ⟨by omega, by omega⟩
    (validIndBound_all ⟨by omega, by omega⟩ (validIndBound_of_boundIn (allBoundIn_imp (appendO_boundIn _ _ _)
      (allBoundIn_imp (appendO_boundIn _ _ _) (allBoundIn_eq _ _ _ _)))))) (termBelow_var (by omega))) (allE_self 0 _ (ofDerives (Γ := []) hMain))
  simp only [Form.subst, appendO_subst (x := 700) (Or.inl (by omega)), Term.subst, ↓reduceIte,
    show (701 : Nat) ≠ 700 by omega, show (702 : Nat) ≠ 700 by omega, show (0 : Nat) ≠ 700 by omega] at h1
  have h2 := allE 701 (.var 2) _ (validIndBound_safe_below (validIndBound_all ⟨by omega, by omega⟩
    (validIndBound_of_boundIn (allBoundIn_imp (appendO_boundIn _ _ _) (allBoundIn_imp (appendO_boundIn _ _ _) (allBoundIn_eq _ _ _ _)))))
    (termBelow_var (by omega))) h1
  simp only [Form.subst, appendO_subst (x := 701) (Or.inl (by omega)), Term.subst, ↓reduceIte,
    show (702 : Nat) ≠ 701 by omega, show (0 : Nat) ≠ 701 by omega, show (1 : Nat) ≠ 701 by omega] at h2
  have h3 := allE 702 (.var 3) _ (safe_of_boundIn_below (allBoundIn_imp (appendO_boundIn _ _ _)
    (allBoundIn_imp (appendO_boundIn _ _ _) (allBoundIn_eq _ _ _ _))) (termBelow_var (by omega))) h2
  simp only [Form.subst, appendO_subst (x := 702) (Or.inl (by omega)), Term.subst, ↓reduceIte,
    show (0 : Nat) ≠ 702 by omega, show (1 : Nat) ≠ 702 by omega, show (2 : Nat) ≠ 702 by omega] at h3
  exact h3

theorem appendO_unique {Γ : List Form} {a b c1 c2 : Term}
    (ha : TermBelow 800 a) (hb : TermBelow 800 b) (hc1 : TermBelow 800 c1) (hc2 : TermBelow 800 c2)
    (h1 : Prov Γ (AppendO a b c1)) (h2 : Prov Γ (AppendO a b c2)) : Prov Γ (.eq c1 c2) := by
  have hi := inst0123 (Γ := Γ) appendO_unique_closed
    (allBoundIn_imp (appendO_boundIn _ _ _) (allBoundIn_imp (appendO_boundIn _ _ _) (allBoundIn_eq _ _ _ _))) ha hb hc1 hc2
  simp only [Form.subst,
    appendO_subst (x := 0) (Or.inl (by omega)), appendO_subst (x := 1) (Or.inl (by omega)),
    appendO_subst (x := 2) (Or.inl (by omega)), appendO_subst (x := 3) (Or.inl (by omega)),
    appendO_subst (x := 906) (Or.inr (by omega)), appendO_subst (x := 907) (Or.inr (by omega)),
    appendO_subst (x := 908) (Or.inr (by omega)), appendO_subst (x := 909) (Or.inr (by omega)),
    Term.subst, ↓reduceIte,
    show (1 : Nat) ≠ 0 by omega, show (2 : Nat) ≠ 0 by omega, show (3 : Nat) ≠ 0 by omega,
    show (2 : Nat) ≠ 1 by omega, show (3 : Nat) ≠ 1 by omega, show (3 : Nat) ≠ 2 by omega,
    show (906 : Nat) ≠ 1 by omega, show (906 : Nat) ≠ 2 by omega, show (906 : Nat) ≠ 3 by omega,
    show (907 : Nat) ≠ 2 by omega, show (907 : Nat) ≠ 3 by omega, show (908 : Nat) ≠ 3 by omega,
    show (907 : Nat) ≠ 906 by omega, show (908 : Nat) ≠ 906 by omega, show (909 : Nat) ≠ 906 by omega,
    show (908 : Nat) ≠ 907 by omega, show (909 : Nat) ≠ 907 by omega, show (909 : Nat) ≠ 908 by omega,
    term_subst_of_not_free a 907 _ (termBelow_not_mem ha (by omega)),
    term_subst_of_not_free a 908 _ (termBelow_not_mem ha (by omega)),
    term_subst_of_not_free a 909 _ (termBelow_not_mem ha (by omega)),
    term_subst_of_not_free b 908 _ (termBelow_not_mem hb (by omega)),
    term_subst_of_not_free b 909 _ (termBelow_not_mem hb (by omega)),
    term_subst_of_not_free c1 909 _ (termBelow_not_mem hc1 (by omega))] at hi
  exact impE (impE hi h1) h2

/-! ### 9b. `AddO` (Left-Absorbing CNF Ordinal Addition) -/

theorem add_eval_subst (t : Term) :
    (addBody.eval (hornDerivable addBody)).subst hornV t =
    .or (.ex hv0 (.eq t (pair3T zeroO (.var hv0) (.var hv0))))
    (.or (.ex hv0 (.ex hv1 (.eq t (pair3T (consO (.var hv0) (.var hv1)) zeroO (consO (.var hv0) (.var hv1))))))
         (.ex hv0 (.ex hv1 (.ex hv2 (.ex hv3 (.ex hv4
           (.and (.eq t (pair3T (consO (.var hv0) (.var hv1)) (consO (.var hv2) (.var hv3)) (.var hv4)))
             (.or (.and (LtO (.var hv0) (.var hv2)) (.eq (.var hv4) (consO (.var hv2) (.var hv3))))
                  (.and (.or (.eq (.var hv0) (.var hv2)) (LtO (.var hv2) (.var hv0)))
                        (.ex hv5 (.and (.eq (.var hv4) (consO (.var hv0) (.var hv5)))
                                       (AddO (.var hv1) (consO (.var hv2) (.var hv3)) (.var hv5))))))))))))) := by
  simp only [addBody, HornBody.eval, form_subst_or, form_subst_and,
    form_subst_ex_ne (show hv0 ≠ hornV by omega), form_subst_ex_ne (show hv1 ≠ hornV by omega),
    form_subst_ex_ne (show hv2 ≠ hornV by omega), form_subst_ex_ne (show hv3 ≠ hornV by omega),
    form_subst_ex_ne (show hv4 ≠ hornV by omega), form_subst_ex_ne (show hv5 ≠ hornV by omega),
    Form.subst, Term.subst, pair3T_subst, consO_subst, cmpO_subst (x := hornV) (Or.inl (by omega)), ↓reduceIte,
    show hv0 ≠ hornV by omega, show hv1 ≠ hornV by omega, show hv2 ≠ hornV by omega,
    show hv3 ≠ hornV by omega, show hv4 ≠ hornV by omega, show hv5 ≠ hornV by omega]
  rfl

theorem addO_congr {Γ : List Form} {a1 b1 c1 a2 b2 c2 : Term}
    (ha1 : TermBelow 800 a1) (hb1 : TermBelow 800 b1) (hc1 : TermBelow 800 c1)
    (ha2 : TermBelow 800 a2) (hb2 : TermBelow 800 b2) (hc2 : TermBelow 800 c2)
    (ha : Prov Γ (.eq a1 a2)) (hb : Prov Γ (.eq b1 b2)) (hc : Prov Γ (.eq c1 c2))
    (h : Prov Γ (AddO a1 b1 c1)) : Prov Γ (AddO a2 b2 c2) :=
  hornDerivable_congr addBody_valid (termBelow_pair3T ha1 hb1 hc1) (termBelow_pair3T ha2 hb2 hc2)
    (pair3_congr ha hb hc) h

theorem addO_zero_left {Γ : List Form} {b : Term} (hb : TermBelow 800 b) :
    Prov Γ (AddO zeroO b b) := by
  refine horn_intro addBody_valid (termBelow_pair3T (termBelow_zeroO 800) hb hb) ?_
  rw [add_eval_subst]
  refine orIL (exI hv0 b _ trivial ?_)
  simp only [Form.subst, pair3T_subst, Term.subst, ↓reduceIte,
    term_subst_of_not_free b hv0 b (termBelow_not_mem hb (by omega))]
  exact eqRefl _

theorem addO_zero_right_closed :
    Derives (.all 0 (.all 1 (AddO (consO (.var 0) (.var 1)) zeroO (consO (.var 0) (.var 1))))) := by
  refine allI 0 (freshInCtx_nil _) (allI 1 (freshInCtx_nil _) ?_)
  refine horn_intro addBody_valid (termBelow_pair3T
    (termBelow_consO (termBelow_var (by omega)) (termBelow_var (by omega))) (termBelow_zeroO 800)
    (termBelow_consO (termBelow_var (by omega)) (termBelow_var (by omega)))) ?_
  rw [add_eval_subst]
  refine orIR (orIL (exI hv0 (.var 0) _ (Or.inr ⟨by simp [Term.vars], trivial⟩) ?_))
  simp only [form_subst_ex_ne (show hv1 ≠ hv0 by omega), Form.subst, pair3T_subst, consO_subst, Term.subst, ↓reduceIte,
    show (0 : Nat) ≠ hv0 by omega, show (1 : Nat) ≠ hv0 by omega, show hv1 ≠ hv0 by omega]
  refine exI hv1 (.var 1) _ trivial ?_
  simp only [Form.subst, pair3T_subst, consO_subst, Term.subst, ↓reduceIte,
    show (0 : Nat) ≠ hv1 by omega, show (1 : Nat) ≠ hv1 by omega]
  exact eqRefl _

theorem addO_zero_right {Γ : List Form} {e r : Term} (he : TermBelow 800 e) (hr : TermBelow 800 r) :
    Prov Γ (AddO (consO e r) zeroO (consO e r)) := by
  have hi := inst01 (Γ := Γ) addO_zero_right_closed (addO_boundIn _ _ _) he hr
  simp only [consO_subst, addO_subst (x := 0) (Or.inl (by omega)), addO_subst (x := 1) (Or.inl (by omega)),
    addO_subst (x := 906) (Or.inr (by omega)), addO_subst (x := 907) (Or.inr (by omega)), Term.subst, ↓reduceIte,
    show (1 : Nat) ≠ 0 by omega, show (906 : Nat) ≠ 1 by omega, show (907 : Nat) ≠ 906 by omega,
    term_subst_of_not_free e 907 _ (termBelow_not_mem he (by omega))] at hi
  exact hi

theorem addO_cons_lt_closed :
    Derives (.all 0 (.all 1 (.all 2 (.all 3 (.imp (LtO (.var 0) (.var 2))
      (AddO (consO (.var 0) (.var 1)) (consO (.var 2) (.var 3)) (consO (.var 2) (.var 3)))))))) := by
  refine allI 0 (freshInCtx_nil _) (allI 1 (freshInCtx_nil _) (allI 2 (freshInCtx_nil _) (allI 3 (freshInCtx_nil _) (impI ?_))))
  refine horn_intro addBody_valid (termBelow_pair3T
    (termBelow_consO (termBelow_var (by omega)) (termBelow_var (by omega)))
    (termBelow_consO (termBelow_var (by omega)) (termBelow_var (by omega)))
    (termBelow_consO (termBelow_var (by omega)) (termBelow_var (by omega)))) ?_
  rw [add_eval_subst]
  have hBi : ∀ a b c d e : Term, AllBoundIn 800 906
      (.and (.eq (pair3T (consO (.var 0) (.var 1)) (consO (.var 2) (.var 3)) (consO (.var 2) (.var 3)))
                 (pair3T (consO a b) (consO c d) e))
        (.or (.and (LtO a c) (.eq e (consO c d)))
             (.and (.or (.eq a c) (LtO c a))
                   (.ex hv5 (.and (.eq e (consO a (.var hv5))) (AddO b (consO c d) (.var hv5))))))) := fun _ _ _ _ _ =>
    allBoundIn_and (allBoundIn_eq _ _ _ _)
      (allBoundIn_or (allBoundIn_and (cmpO_boundIn _ _ _) (allBoundIn_eq _ _ _ _))
        (allBoundIn_and (allBoundIn_or (allBoundIn_eq _ _ _ _) (cmpO_boundIn _ _ _))
          (allBoundIn_ex (by omega) (by omega) (allBoundIn_and (allBoundIn_eq _ _ _ _) (addO_boundIn _ _ _)))))
  refine orIR (orIR ?_)
  refine exI hv0 (.var 0) _ (safe_of_boundIn_below (allBoundIn_ex (by omega) (by omega)
    (allBoundIn_ex (by omega) (by omega) (allBoundIn_ex (by omega) (by omega) (allBoundIn_ex (by omega) (by omega) (hBi _ _ _ _ _))))) (termBelow_var (by omega))) ?_
  simp only [form_subst_ex_ne (show hv1 ≠ hv0 by omega), form_subst_ex_ne (show hv2 ≠ hv0 by omega),
    form_subst_ex_ne (show hv3 ≠ hv0 by omega), form_subst_ex_ne (show hv4 ≠ hv0 by omega), form_subst_ex_ne (show hv5 ≠ hv0 by omega),
    form_subst_and, form_subst_or, Form.subst, pair3T_subst, consO_subst,
    cmpO_subst (x := hv0) (Or.inl (by omega)), addO_subst (x := hv0) (Or.inl (by omega)), Term.subst, ↓reduceIte,
    show (0 : Nat) ≠ hv0 by omega, show (1 : Nat) ≠ hv0 by omega, show (2 : Nat) ≠ hv0 by omega, show (3 : Nat) ≠ hv0 by omega,
    show hv1 ≠ hv0 by omega, show hv2 ≠ hv0 by omega, show hv3 ≠ hv0 by omega, show hv4 ≠ hv0 by omega, show hv5 ≠ hv0 by omega]
  refine exI hv1 (.var 1) _ (safe_of_boundIn_below (allBoundIn_ex (by omega) (by omega)
    (allBoundIn_ex (by omega) (by omega) (allBoundIn_ex (by omega) (by omega) (hBi _ _ _ _ _)))) (termBelow_var (by omega))) ?_
  simp only [form_subst_ex_ne (show hv2 ≠ hv1 by omega), form_subst_ex_ne (show hv3 ≠ hv1 by omega),
    form_subst_ex_ne (show hv4 ≠ hv1 by omega), form_subst_ex_ne (show hv5 ≠ hv1 by omega),
    form_subst_and, form_subst_or, Form.subst, pair3T_subst, consO_subst,
    cmpO_subst (x := hv1) (Or.inl (by omega)), addO_subst (x := hv1) (Or.inl (by omega)), Term.subst, ↓reduceIte,
    show (0 : Nat) ≠ hv1 by omega, show (1 : Nat) ≠ hv1 by omega, show (2 : Nat) ≠ hv1 by omega, show (3 : Nat) ≠ hv1 by omega,
    show hv2 ≠ hv1 by omega, show hv3 ≠ hv1 by omega, show hv4 ≠ hv1 by omega, show hv5 ≠ hv1 by omega]
  refine exI hv2 (.var 2) _ (safe_of_boundIn_below (allBoundIn_ex (by omega) (by omega)
    (allBoundIn_ex (by omega) (by omega) (hBi _ _ _ _ _))) (termBelow_var (by omega))) ?_
  simp only [form_subst_ex_ne (show hv3 ≠ hv2 by omega), form_subst_ex_ne (show hv4 ≠ hv2 by omega),
    form_subst_ex_ne (show hv5 ≠ hv2 by omega), form_subst_and, form_subst_or, Form.subst, pair3T_subst, consO_subst,
    cmpO_subst (x := hv2) (Or.inl (by omega)), addO_subst (x := hv2) (Or.inl (by omega)), Term.subst, ↓reduceIte,
    show (0 : Nat) ≠ hv2 by omega, show (1 : Nat) ≠ hv2 by omega, show (2 : Nat) ≠ hv2 by omega, show (3 : Nat) ≠ hv2 by omega,
    show hv3 ≠ hv2 by omega, show hv4 ≠ hv2 by omega, show hv5 ≠ hv2 by omega]
  refine exI hv3 (.var 3) _ (safe_of_boundIn_below (allBoundIn_ex (by omega) (by omega) (hBi _ _ _ _ _)) (termBelow_var (by omega))) ?_
  simp only [form_subst_ex_ne (show hv4 ≠ hv3 by omega), form_subst_ex_ne (show hv5 ≠ hv3 by omega),
    form_subst_and, form_subst_or, Form.subst, pair3T_subst, consO_subst,
    cmpO_subst (x := hv3) (Or.inl (by omega)), addO_subst (x := hv3) (Or.inl (by omega)), Term.subst, ↓reduceIte,
    show (0 : Nat) ≠ hv3 by omega, show (1 : Nat) ≠ hv3 by omega, show (2 : Nat) ≠ hv3 by omega, show (3 : Nat) ≠ hv3 by omega,
    show hv4 ≠ hv3 by omega, show hv5 ≠ hv3 by omega]
  refine exI hv4 (consO (.var 2) (.var 3)) _ (safe_of_boundIn_below (hBi _ _ _ _ _)
    (termBelow_consO (termBelow_var (by omega)) (termBelow_var (by omega)))) ?_
  simp only [form_subst_ex_ne (show hv5 ≠ hv4 by omega), form_subst_and, form_subst_or, Form.subst, pair3T_subst, consO_subst,
    cmpO_subst (x := hv4) (Or.inl (by omega)), addO_subst (x := hv4) (Or.inl (by omega)), Term.subst, ↓reduceIte,
    show (0 : Nat) ≠ hv4 by omega, show (1 : Nat) ≠ hv4 by omega, show (2 : Nat) ≠ hv4 by omega, show (3 : Nat) ≠ hv4 by omega,
    show hv5 ≠ hv4 by omega]
  exact andI (eqRefl _) (orIL (andI assumeHead (eqRefl _)))

theorem addO_cons_lt {Γ : List Form} {e1 r1 e2 r2 : Term}
    (he1 : TermBelow 800 e1) (hr1 : TermBelow 800 r1) (he2 : TermBelow 800 e2) (hr2 : TermBelow 800 r2)
    (hlt : Prov Γ (LtO e1 e2)) : Prov Γ (AddO (consO e1 r1) (consO e2 r2) (consO e2 r2)) := by
  have hi := inst0123 (Γ := Γ) addO_cons_lt_closed (allBoundIn_imp (cmpO_boundIn _ _ _) (addO_boundIn _ _ _)) he1 hr1 he2 hr2
  simp only [Form.subst, consO_subst,
    cmpO_subst (x := 0) (Or.inl (by omega)), cmpO_subst (x := 1) (Or.inl (by omega)),
    cmpO_subst (x := 2) (Or.inl (by omega)), cmpO_subst (x := 3) (Or.inl (by omega)),
    cmpO_subst (x := 906) (Or.inr (by omega)), cmpO_subst (x := 907) (Or.inr (by omega)),
    cmpO_subst (x := 908) (Or.inr (by omega)), cmpO_subst (x := 909) (Or.inr (by omega)),
    addO_subst (x := 0) (Or.inl (by omega)), addO_subst (x := 1) (Or.inl (by omega)),
    addO_subst (x := 2) (Or.inl (by omega)), addO_subst (x := 3) (Or.inl (by omega)),
    addO_subst (x := 906) (Or.inr (by omega)), addO_subst (x := 907) (Or.inr (by omega)),
    addO_subst (x := 908) (Or.inr (by omega)), addO_subst (x := 909) (Or.inr (by omega)),
    Term.subst, ↓reduceIte,
    show (1 : Nat) ≠ 0 by omega, show (2 : Nat) ≠ 0 by omega, show (3 : Nat) ≠ 0 by omega,
    show (2 : Nat) ≠ 1 by omega, show (3 : Nat) ≠ 1 by omega, show (3 : Nat) ≠ 2 by omega,
    show (906 : Nat) ≠ 1 by omega, show (906 : Nat) ≠ 2 by omega, show (906 : Nat) ≠ 3 by omega,
    show (907 : Nat) ≠ 2 by omega, show (907 : Nat) ≠ 3 by omega, show (908 : Nat) ≠ 3 by omega,
    show (907 : Nat) ≠ 906 by omega, show (908 : Nat) ≠ 906 by omega, show (909 : Nat) ≠ 906 by omega,
    show (908 : Nat) ≠ 907 by omega, show (909 : Nat) ≠ 907 by omega, show (909 : Nat) ≠ 908 by omega,
    term_subst_of_not_free e1 907 _ (termBelow_not_mem he1 (by omega)),
    term_subst_of_not_free e1 908 _ (termBelow_not_mem he1 (by omega)),
    term_subst_of_not_free e1 909 _ (termBelow_not_mem he1 (by omega)),
    term_subst_of_not_free r1 908 _ (termBelow_not_mem hr1 (by omega)),
    term_subst_of_not_free r1 909 _ (termBelow_not_mem hr1 (by omega)),
    term_subst_of_not_free e2 909 _ (termBelow_not_mem he2 (by omega))] at hi
  exact impE hi hlt

theorem addO_cons_ge_closed :
    Derives (.all 906 (.all 907 (.all 908 (.all 909 (.all 910
      (.imp (.or (.eq (.var 906) (.var 908)) (LtO (.var 908) (.var 906)))
        (.imp (AddO (.var 907) (consO (.var 908) (.var 909)) (.var 910))
          (AddO (consO (.var 906) (.var 907)) (consO (.var 908) (.var 909)) (consO (.var 906) (.var 910)))))))))) := by
  refine allI 906 (freshInCtx_nil _) (allI 907 (freshInCtx_nil _) (allI 908 (freshInCtx_nil _)
    (allI 909 (freshInCtx_nil _) (allI 910 (freshInCtx_nil _) (impI (impI ?_))))))
  refine horn_intro_out addBody_valid (termOutside_pair3T
    (termOutside_consO (termOutside_var_ge (by omega)) (termOutside_var_ge (by omega)))
    (termOutside_consO (termOutside_var_ge (by omega)) (termOutside_var_ge (by omega)))
    (termOutside_consO (termOutside_var_ge (by omega)) (termOutside_var_ge (by omega)))) ?_
  rw [add_eval_subst]
  have hBi : ∀ a b c d e : Term, AllBoundIn 800 906
      (.and (.eq (pair3T (consO (.var 906) (.var 907)) (consO (.var 908) (.var 909)) (consO (.var 906) (.var 910)))
                 (pair3T (consO a b) (consO c d) e))
        (.or (.and (LtO a c) (.eq e (consO c d)))
             (.and (.or (.eq a c) (LtO c a))
                   (.ex hv5 (.and (.eq e (consO a (.var hv5))) (AddO b (consO c d) (.var hv5))))))) := fun _ _ _ _ _ =>
    allBoundIn_and (allBoundIn_eq _ _ _ _)
      (allBoundIn_or (allBoundIn_and (cmpO_boundIn _ _ _) (allBoundIn_eq _ _ _ _))
        (allBoundIn_and (allBoundIn_or (allBoundIn_eq _ _ _ _) (cmpO_boundIn _ _ _))
          (allBoundIn_ex (by omega) (by omega) (allBoundIn_and (allBoundIn_eq _ _ _ _) (addO_boundIn _ _ _)))))
  refine orIR (orIR ?_)
  refine exI hv0 (.var 906) _ (safe_of_boundIn_outside (allBoundIn_ex (by omega) (by omega)
    (allBoundIn_ex (by omega) (by omega) (allBoundIn_ex (by omega) (by omega) (allBoundIn_ex (by omega) (by omega) (hBi _ _ _ _ _))))) (termOutside_var_ge (by omega))) ?_
  simp only [form_subst_ex_ne (show hv1 ≠ hv0 by omega), form_subst_ex_ne (show hv2 ≠ hv0 by omega),
    form_subst_ex_ne (show hv3 ≠ hv0 by omega), form_subst_ex_ne (show hv4 ≠ hv0 by omega), form_subst_ex_ne (show hv5 ≠ hv0 by omega),
    form_subst_and, form_subst_or, Form.subst, pair3T_subst, consO_subst,
    cmpO_subst (x := hv0) (Or.inl (by omega)), addO_subst (x := hv0) (Or.inl (by omega)), Term.subst, ↓reduceIte,
    show (906 : Nat) ≠ hv0 by omega, show (907 : Nat) ≠ hv0 by omega, show (908 : Nat) ≠ hv0 by omega,
    show (909 : Nat) ≠ hv0 by omega, show (910 : Nat) ≠ hv0 by omega,
    show hv1 ≠ hv0 by omega, show hv2 ≠ hv0 by omega, show hv3 ≠ hv0 by omega, show hv4 ≠ hv0 by omega, show hv5 ≠ hv0 by omega]
  refine exI hv1 (.var 907) _ (safe_of_boundIn_outside (allBoundIn_ex (by omega) (by omega)
    (allBoundIn_ex (by omega) (by omega) (allBoundIn_ex (by omega) (by omega) (hBi _ _ _ _ _)))) (termOutside_var_ge (by omega))) ?_
  simp only [form_subst_ex_ne (show hv2 ≠ hv1 by omega), form_subst_ex_ne (show hv3 ≠ hv1 by omega),
    form_subst_ex_ne (show hv4 ≠ hv1 by omega), form_subst_ex_ne (show hv5 ≠ hv1 by omega),
    form_subst_and, form_subst_or, Form.subst, pair3T_subst, consO_subst,
    cmpO_subst (x := hv1) (Or.inl (by omega)), addO_subst (x := hv1) (Or.inl (by omega)), Term.subst, ↓reduceIte,
    show (906 : Nat) ≠ hv1 by omega, show (907 : Nat) ≠ hv1 by omega, show (908 : Nat) ≠ hv1 by omega,
    show (909 : Nat) ≠ hv1 by omega, show (910 : Nat) ≠ hv1 by omega,
    show hv2 ≠ hv1 by omega, show hv3 ≠ hv1 by omega, show hv4 ≠ hv1 by omega, show hv5 ≠ hv1 by omega]
  refine exI hv2 (.var 908) _ (safe_of_boundIn_outside (allBoundIn_ex (by omega) (by omega)
    (allBoundIn_ex (by omega) (by omega) (hBi _ _ _ _ _))) (termOutside_var_ge (by omega))) ?_
  simp only [form_subst_ex_ne (show hv3 ≠ hv2 by omega), form_subst_ex_ne (show hv4 ≠ hv2 by omega),
    form_subst_ex_ne (show hv5 ≠ hv2 by omega), form_subst_and, form_subst_or, Form.subst, pair3T_subst, consO_subst,
    cmpO_subst (x := hv2) (Or.inl (by omega)), addO_subst (x := hv2) (Or.inl (by omega)), Term.subst, ↓reduceIte,
    show (906 : Nat) ≠ hv2 by omega, show (907 : Nat) ≠ hv2 by omega, show (908 : Nat) ≠ hv2 by omega,
    show (909 : Nat) ≠ hv2 by omega, show (910 : Nat) ≠ hv2 by omega,
    show hv3 ≠ hv2 by omega, show hv4 ≠ hv2 by omega, show hv5 ≠ hv2 by omega]
  refine exI hv3 (.var 909) _ (safe_of_boundIn_outside (allBoundIn_ex (by omega) (by omega) (hBi _ _ _ _ _)) (termOutside_var_ge (by omega))) ?_
  simp only [form_subst_ex_ne (show hv4 ≠ hv3 by omega), form_subst_ex_ne (show hv5 ≠ hv3 by omega),
    form_subst_and, form_subst_or, Form.subst, pair3T_subst, consO_subst,
    cmpO_subst (x := hv3) (Or.inl (by omega)), addO_subst (x := hv3) (Or.inl (by omega)), Term.subst, ↓reduceIte,
    show (906 : Nat) ≠ hv3 by omega, show (907 : Nat) ≠ hv3 by omega, show (908 : Nat) ≠ hv3 by omega,
    show (909 : Nat) ≠ hv3 by omega, show (910 : Nat) ≠ hv3 by omega, show hv4 ≠ hv3 by omega, show hv5 ≠ hv3 by omega]
  refine exI hv4 (consO (.var 906) (.var 910)) _ (safe_of_boundIn_outside (hBi _ _ _ _ _)
    (termOutside_consO (termOutside_var_ge (by omega)) (termOutside_var_ge (by omega)))) ?_
  simp only [form_subst_ex_ne (show hv5 ≠ hv4 by omega), form_subst_and, form_subst_or, Form.subst, pair3T_subst, consO_subst,
    cmpO_subst (x := hv4) (Or.inl (by omega)), addO_subst (x := hv4) (Or.inl (by omega)), Term.subst, ↓reduceIte,
    show (906 : Nat) ≠ hv4 by omega, show (907 : Nat) ≠ hv4 by omega, show (908 : Nat) ≠ hv4 by omega,
    show (909 : Nat) ≠ hv4 by omega, show (910 : Nat) ≠ hv4 by omega, show hv5 ≠ hv4 by omega]
  refine andI (eqRefl _) (orIR (andI (weakHead assumeHead) ?_))
  refine exI hv5 (.var 910) _ (safe_of_boundIn_outside (allBoundIn_and (allBoundIn_eq _ _ _ _) (addO_boundIn _ _ _)) (termOutside_var_ge (by omega))) ?_
  simp only [form_subst_and, Form.subst, consO_subst, addO_subst (x := hv5) (Or.inl (by omega)), Term.subst, ↓reduceIte,
    show (906 : Nat) ≠ hv5 by omega, show (907 : Nat) ≠ hv5 by omega, show (908 : Nat) ≠ hv5 by omega,
    show (909 : Nat) ≠ hv5 by omega, show (910 : Nat) ≠ hv5 by omega]
  exact andI (eqRefl _) assumeHead

theorem addO_cons_ge {Γ : List Form} {e1 r1 e2 r2 c : Term}
    (he1 : TermBelow 800 e1) (hr1 : TermBelow 800 r1) (he2 : TermBelow 800 e2)
    (hr2 : TermBelow 800 r2) (hc : TermBelow 800 c)
    (hge : Prov Γ (.or (.eq e1 e2) (LtO e2 e1)))
    (hrec : Prov Γ (AddO r1 (consO e2 r2) c)) :
    Prov Γ (AddO (consO e1 r1) (consO e2 r2) (consO e1 c)) := by
  have hi := inst5 (Γ := Γ) addO_cons_ge_closed
    (allBoundIn_imp (allBoundIn_or (allBoundIn_eq _ _ _ _) (cmpO_boundIn _ _ _))
      (allBoundIn_imp (addO_boundIn _ _ _) (addO_boundIn _ _ _))) he1 hr1 he2 hr2 hc
  simp only [Form.subst, form_subst_or, consO_subst, Term.subst, ↓reduceIte,
    show (907 : Nat) ≠ 906 by omega, show (908 : Nat) ≠ 906 by omega, show (909 : Nat) ≠ 906 by omega, show (910 : Nat) ≠ 906 by omega,
    show (908 : Nat) ≠ 907 by omega, show (909 : Nat) ≠ 907 by omega, show (910 : Nat) ≠ 907 by omega,
    show (909 : Nat) ≠ 908 by omega, show (910 : Nat) ≠ 908 by omega, show (910 : Nat) ≠ 909 by omega,
    cmpO_subst (x := 906) (Or.inr (by omega)), cmpO_subst (x := 907) (Or.inr (by omega)),
    cmpO_subst (x := 908) (Or.inr (by omega)), cmpO_subst (x := 909) (Or.inr (by omega)), cmpO_subst (x := 910) (Or.inr (by omega)),
    addO_subst (x := 906) (Or.inr (by omega)), addO_subst (x := 907) (Or.inr (by omega)),
    addO_subst (x := 908) (Or.inr (by omega)), addO_subst (x := 909) (Or.inr (by omega)), addO_subst (x := 910) (Or.inr (by omega)),
    term_subst_of_not_free e1 907 _ (termBelow_not_mem he1 (by omega)),
    term_subst_of_not_free e1 908 _ (termBelow_not_mem he1 (by omega)),
    term_subst_of_not_free e1 909 _ (termBelow_not_mem he1 (by omega)),
    term_subst_of_not_free e1 910 _ (termBelow_not_mem he1 (by omega)),
    term_subst_of_not_free r1 908 _ (termBelow_not_mem hr1 (by omega)),
    term_subst_of_not_free r1 909 _ (termBelow_not_mem hr1 (by omega)),
    term_subst_of_not_free r1 910 _ (termBelow_not_mem hr1 (by omega)),
    term_subst_of_not_free e2 909 _ (termBelow_not_mem he2 (by omega)),
    term_subst_of_not_free e2 910 _ (termBelow_not_mem he2 (by omega)),
    term_subst_of_not_free r2 910 _ (termBelow_not_mem hr2 (by omega))] at hi
  exact impE (impE hi hge) hrec

/-- 4-way elimination of `AddO a b c` into fresh `v1 < v2 < v3 < v4 < v5 < 800`. -/
theorem addO_cases {Γ : List Form} {a b c : Term} {q : Form} (v1 v2 v3 v4 v5 : Nat)
    (ha : TermBelow 800 a) (hb : TermBelow 800 b) (hc : TermBelow 800 c)
    (hvlt : v1 < v2 ∧ v2 < v3 ∧ v3 < v4 ∧ v4 < v5 ∧ v5 < 800)
    (hΓLow : ∀ y, 800 ≤ y → FreshInCtx y Γ) (hqLow : AllFreeBelow 800 q)
    (hvΓ : FreshInCtx v1 Γ ∧ FreshInCtx v2 Γ ∧ FreshInCtx v3 Γ ∧ FreshInCtx v4 Γ ∧ FreshInCtx v5 Γ)
    (hvq : v1 ∉ q.freeVars ∧ v2 ∉ q.freeVars ∧ v3 ∉ q.freeVars ∧ v4 ∉ q.freeVars ∧ v5 ∉ q.freeVars)
    (hva : v1 ∉ a.vars ∧ v2 ∉ a.vars ∧ v3 ∉ a.vars ∧ v4 ∉ a.vars ∧ v5 ∉ a.vars)
    (hvb : v1 ∉ b.vars ∧ v2 ∉ b.vars ∧ v3 ∉ b.vars ∧ v4 ∉ b.vars ∧ v5 ∉ b.vars)
    (hvc : v1 ∉ c.vars ∧ v2 ∉ c.vars ∧ v3 ∉ c.vars ∧ v4 ∉ c.vars ∧ v5 ∉ c.vars)
    (h : Prov Γ (AddO a b c))
    (hZL : Prov (.and (.eq a zeroO) (.eq c b) :: Γ) q)
    (hZR : Prov (.and (.eq a (consO (.var v1) (.var v2))) (.and (.eq b zeroO) (.eq c a)) :: Γ) q)
    (hLt : Prov (.and (.eq a (consO (.var v1) (.var v2)))
                 (.and (.eq b (consO (.var v3) (.var v4))) (.and (LtO (.var v1) (.var v3)) (.eq c b))) :: Γ) q)
    (hGe : Prov (.and (.eq a (consO (.var v1) (.var v2)))
                 (.and (.eq b (consO (.var v3) (.var v4)))
                 (.and (.or (.eq (.var v1) (.var v3)) (LtO (.var v3) (.var v1)))
                 (.and (.eq c (consO (.var v1) (.var v5))) (AddO (.var v2) b (.var v5))))) :: Γ) q) :
    Prov Γ q := by
  have he := horn_elim addBody_valid (termBelow_pair3T ha hb hc) h
  rw [add_eval_subst] at he
  refine orE3 he ?_ ?_ ?_
  · refine exE hv0 (freshInCtx_cons (not_mem_freeVars_ex_self hv0 _) (hΓLow hv0 (by omega)))
      (allFreeBelow_not_mem hqLow (by omega)) assumeHead ?_
    haveP hp := pair3_inj assumeHead
    exact cut (andI (andEL (andEL hp)) (eqTrans (andER hp) (eqSymm (andER (andEL hp)))))
      (weakSub (fun f hf => by rcases List.mem_cons.mp hf with rfl | hm; exact List.mem_cons_self; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hm))) hZL)
  · refine exE2_as hv0 hv1 v1 v2 assumeHead ⟨by omega, by omega⟩ (by omega)
      (allBoundIn_eq _ _ _ _) (by omega) (by omega) (by omega)
      (freshInCtx_cons (not_mem_freeVars_ex_self hv0 _) (hΓLow hv0 (by omega)))
      (freshInCtx_cons (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex_self hv1 _))) (hΓLow hv1 (by omega)))
      (allFreeBelow_not_mem hqLow (by omega)) (allFreeBelow_not_mem hqLow (by omega))
      (freshInCtx_cons (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr
        (by simp [Form.freeVars, pair3T_vars, consO_vars, Term.vars]; exact ⟨⟨hva.1, hvb.1, hvc.1⟩, by omega, by omega⟩))))) hvΓ.1)
      (freshInCtx_cons (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr
        (by simp [Form.freeVars, pair3T_vars, consO_vars, Term.vars]; exact ⟨⟨hva.2.1, hvb.2.1, hvc.2.1⟩, by omega, by omega⟩))))) hvΓ.2.1)
      hvq.1 hvq.2.1
      (by simp [Form.freeVars, pair3T_vars, consO_vars, Term.vars]; exact ⟨⟨hva.1, hvb.1, hvc.1⟩, by omega, by omega⟩)
      (by simp [Form.freeVars, pair3T_vars, consO_vars, Term.vars]; exact ⟨⟨hva.2.1, hvb.2.1, hvc.2.1⟩, by omega, by omega⟩) ?_
    simp only [Form.subst, pair3T_subst, consO_subst, Term.subst, ↓reduceIte,
      show hv1 ≠ hv0 by omega, show v1 ≠ hv1 by omega,
      term_subst_of_not_free a hv0 _ (termBelow_not_mem ha (by omega)),
      term_subst_of_not_free a hv1 _ (termBelow_not_mem ha (by omega)),
      term_subst_of_not_free b hv0 _ (termBelow_not_mem hb (by omega)),
      term_subst_of_not_free b hv1 _ (termBelow_not_mem hb (by omega)),
      term_subst_of_not_free c hv0 _ (termBelow_not_mem hc (by omega)),
      term_subst_of_not_free c hv1 _ (termBelow_not_mem hc (by omega))]
    haveP hp := pair3_inj assumeHead
    exact cut (andI (andEL (andEL hp)) (andI (andER (andEL hp)) (eqTrans (andER hp) (eqSymm (andEL (andEL hp))))))
      (weakSub (fun f hf => by rcases List.mem_cons.mp hf with rfl | hm; exact List.mem_cons_self; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hm))) hZR)
  · -- Case 3: unpack hv0..hv3 directly into v1..v4, then hv4, then hv5 into v5!
    have hInnerNF : ∀ v, v < 800 → v ∉ a.vars → v ∉ b.vars → v ∉ c.vars →
        v ∉ (Form.ex hv4 (.and (.eq (pair3T a b c) (pair3T (consO (.var hv0) (.var hv1)) (consO (.var hv2) (.var hv3)) (.var hv4)))
          (.or (.and (LtO (.var hv0) (.var hv2)) (.eq (.var hv4) (consO (.var hv2) (.var hv3))))
               (.and (.or (.eq (.var hv0) (.var hv2)) (LtO (.var hv2) (.var hv0)))
                     (.ex hv5 (.and (.eq (.var hv4) (consO (.var hv0) (.var hv5)))
                                    (AddO (.var hv1) (consO (.var hv2) (.var hv3)) (.var hv5)))))))).freeVars := fun v hv ha' hb' hc' =>
      not_mem_freeVars_ex (Or.inr (not_mem_freeVars_and
        (by simp [Form.freeVars, pair3T_vars, consO_vars, Term.vars]; exact ⟨⟨ha', hb', hc'⟩, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩, by omega⟩)
        (not_mem_freeVars_or
          (not_mem_freeVars_and (hornDerivable_not_free cmpBody_valid (by simp [pair3T_vars, Term.vars]; omega))
            (by simp [Form.freeVars, consO_vars, Term.vars]; omega))
          (not_mem_freeVars_and
            (not_mem_freeVars_or (by simp [Form.freeVars, Term.vars]; omega)
              (hornDerivable_not_free cmpBody_valid (by simp [pair3T_vars, Term.vars]; omega)))
            (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_and (by simp [Form.freeVars, consO_vars, Term.vars]; omega)
              (hornDerivable_not_free addBody_valid (by simp [pair3T_vars, consO_vars, Term.vars]; omega)))))))))
    refine exE4_as hv0 hv1 hv2 hv3 v1 v2 v3 v4 assumeHead
      ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ ⟨by omega, by omega, by omega⟩
      (allBoundIn_ex (by omega) (by omega) (allBoundIn_and (allBoundIn_eq _ _ _ _)
        (allBoundIn_or (allBoundIn_and (cmpO_boundIn _ _ _) (allBoundIn_eq _ _ _ _))
          (allBoundIn_and (allBoundIn_or (allBoundIn_eq _ _ _ _) (cmpO_boundIn _ _ _))
            (allBoundIn_ex (by omega) (by omega) (allBoundIn_and (allBoundIn_eq _ _ _ _) (addO_boundIn _ _ _)))))))
      ⟨hvlt.1, hvlt.2.1, hvlt.2.2.1, by omega⟩
      ⟨freshInCtx_cons (not_mem_freeVars_ex_self hv0 _) (hΓLow hv0 (by omega)),
       freshInCtx_cons (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex_self hv1 _))) (hΓLow hv1 (by omega)),
       freshInCtx_cons (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex_self hv2 _))))) (hΓLow hv2 (by omega)),
       freshInCtx_cons (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex_self hv3 _))))))) (hΓLow hv3 (by omega))⟩
      ⟨allFreeBelow_not_mem hqLow (by omega), allFreeBelow_not_mem hqLow (by omega),
       allFreeBelow_not_mem hqLow (by omega), allFreeBelow_not_mem hqLow (by omega)⟩
      ⟨freshInCtx_cons (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (hInnerNF v1 (by omega) hva.1 hvb.1 hvc.1))))))))) hvΓ.1,
       freshInCtx_cons (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (hInnerNF v2 (by omega) hva.2.1 hvb.2.1 hvc.2.1))))))))) hvΓ.2.1,
       freshInCtx_cons (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (hInnerNF v3 (by omega) hva.2.2.1 hvb.2.2.1 hvc.2.2.1))))))))) hvΓ.2.2.1,
       freshInCtx_cons (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (hInnerNF v4 (by omega) hva.2.2.2.1 hvb.2.2.2.1 hvc.2.2.2.1))))))))) hvΓ.2.2.2.1⟩
      ⟨hvq.1, hvq.2.1, hvq.2.2.1, hvq.2.2.2.1⟩
      ⟨hInnerNF v1 (by omega) hva.1 hvb.1 hvc.1, hInnerNF v2 (by omega) hva.2.1 hvb.2.1 hvc.2.1,
       hInnerNF v3 (by omega) hva.2.2.1 hvb.2.2.1 hvc.2.2.1, hInnerNF v4 (by omega) hva.2.2.2.1 hvb.2.2.2.1 hvc.2.2.2.1⟩ ?_
    simp only [form_subst_ex_ne (show hv4 ≠ hv0 by omega), form_subst_ex_ne (show hv4 ≠ hv1 by omega),
      form_subst_ex_ne (show hv4 ≠ hv2 by omega), form_subst_ex_ne (show hv4 ≠ hv3 by omega),
      form_subst_ex_ne (show hv5 ≠ hv0 by omega), form_subst_ex_ne (show hv5 ≠ hv1 by omega),
      form_subst_ex_ne (show hv5 ≠ hv2 by omega), form_subst_ex_ne (show hv5 ≠ hv3 by omega),
      form_subst_and, form_subst_or, Form.subst, pair3T_subst, consO_subst,
      cmpO_subst (x := hv0) (Or.inl (by omega)), cmpO_subst (x := hv1) (Or.inl (by omega)),
      cmpO_subst (x := hv2) (Or.inl (by omega)), cmpO_subst (x := hv3) (Or.inl (by omega)),
      addO_subst (x := hv0) (Or.inl (by omega)), addO_subst (x := hv1) (Or.inl (by omega)),
      addO_subst (x := hv2) (Or.inl (by omega)), addO_subst (x := hv3) (Or.inl (by omega)),
      Term.subst, ↓reduceIte,
      show hv1 ≠ hv0 by omega, show hv2 ≠ hv0 by omega, show hv3 ≠ hv0 by omega, show hv4 ≠ hv0 by omega, show hv5 ≠ hv0 by omega,
      show hv2 ≠ hv1 by omega, show hv3 ≠ hv1 by omega, show hv4 ≠ hv1 by omega, show hv5 ≠ hv1 by omega,
      show hv3 ≠ hv2 by omega, show hv4 ≠ hv2 by omega, show hv5 ≠ hv2 by omega,
      show hv4 ≠ hv3 by omega, show hv5 ≠ hv3 by omega,
      show v1 ≠ hv1 by omega, show v1 ≠ hv2 by omega, show v1 ≠ hv3 by omega,
      show v2 ≠ hv2 by omega, show v2 ≠ hv3 by omega, show v3 ≠ hv3 by omega,
      term_subst_of_not_free a hv0 _ (termBelow_not_mem ha (by omega)),
      term_subst_of_not_free a hv1 _ (termBelow_not_mem ha (by omega)),
      term_subst_of_not_free a hv2 _ (termBelow_not_mem ha (by omega)),
      term_subst_of_not_free a hv3 _ (termBelow_not_mem ha (by omega)),
      term_subst_of_not_free b hv0 _ (termBelow_not_mem hb (by omega)),
      term_subst_of_not_free b hv1 _ (termBelow_not_mem hb (by omega)),
      term_subst_of_not_free b hv2 _ (termBelow_not_mem hb (by omega)),
      term_subst_of_not_free b hv3 _ (termBelow_not_mem hb (by omega)),
      term_subst_of_not_free c hv0 _ (termBelow_not_mem hc (by omega)),
      term_subst_of_not_free c hv1 _ (termBelow_not_mem hc (by omega)),
      term_subst_of_not_free c hv2 _ (termBelow_not_mem hc (by omega)),
      term_subst_of_not_free c hv3 _ (termBelow_not_mem hc (by omega))]
    refine exE hv4
      (freshInCtx_cons (not_mem_freeVars_ex_self hv4 _)
        (freshInCtx_cons (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex_self hv4 _))))))))) (hΓLow hv4 (by omega))))
      (allFreeBelow_not_mem hqLow (by omega)) assumeHead ?_
    haveP hp := pair3_inj (andEL assumeHead)
    refine orE (andER assumeHead) ?_ ?_
    · exact cut (andI (andEL (andEL (weakHead hp))) (andI (andER (andEL (weakHead hp)))
        (andI (andEL assumeHead) (eqTrans (andER (weakHead hp)) (eqTrans (andER assumeHead) (eqSymm (andER (andEL (weakHead hp)))))))))
        (weakSub (fun f hf => by rcases List.mem_cons.mp hf with rfl | hm; exact List.mem_cons_self; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hm))))) hLt)
    · have hGeNF : ∀ v, v = hv5 ∨ (v = v5) →
          v ∉ (Form.and (.or (.eq (.var v1) (.var v3)) (LtO (.var v3) (.var v1)))
                (.ex hv5 (.and (.eq (.var hv4) (consO (.var v1) (.var hv5))) (AddO (.var v2) (consO (.var v3) (.var v4)) (.var hv5))))).freeVars := by
        intro v hv; rcases hv with rfl | rfl
        · exact not_mem_freeVars_and (not_mem_freeVars_or (by simp [Form.freeVars, Term.vars]; omega)
            (hornDerivable_not_free cmpBody_valid (by simp [pair3T_vars, Term.vars]; omega))) (not_mem_freeVars_ex_self hv5 _)
        · exact not_mem_freeVars_and (not_mem_freeVars_or (by simp [Form.freeVars, Term.vars]; omega)
            (hornDerivable_not_free cmpBody_valid (by simp [pair3T_vars, Term.vars]; omega)))
            (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_and (by simp [Form.freeVars, consO_vars, Term.vars]; omega)
              (hornDerivable_not_free addBody_valid (by simp [pair3T_vars, consO_vars, Term.vars]; omega)))))
      have hMidNF : ∀ v, v = hv5 ∨ v = v5 →
          v ∉ (Form.and (.eq (pair3T a b c) (pair3T (consO (.var v1) (.var v2)) (consO (.var v3) (.var v4)) (.var hv4)))
            (.or (.and (LtO (.var v1) (.var v3)) (.eq (.var hv4) (consO (.var v3) (.var v4))))
                 (.and (.or (.eq (.var v1) (.var v3)) (LtO (.var v3) (.var v1)))
                       (.ex hv5 (.and (.eq (.var hv4) (consO (.var v1) (.var hv5)))
                                      (AddO (.var v2) (consO (.var v3) (.var v4)) (.var hv5))))))).freeVars := by
        intro v hv
        have ha' : v ∉ a.vars := by rcases hv with rfl | rfl; exact termBelow_not_mem ha (by omega); exact hva.2.2.2.2
        have hb' : v ∉ b.vars := by rcases hv with rfl | rfl; exact termBelow_not_mem hb (by omega); exact hvb.2.2.2.2
        have hc' : v ∉ c.vars := by rcases hv with rfl | rfl; exact termBelow_not_mem hc (by omega); exact hvc.2.2.2.2
        exact not_mem_freeVars_and
          (by simp [Form.freeVars, pair3T_vars, consO_vars, Term.vars]; rcases hv with rfl | rfl <;> exact ⟨⟨ha', hb', hc'⟩, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩, by omega⟩)
          (not_mem_freeVars_or
            (not_mem_freeVars_and (hornDerivable_not_free cmpBody_valid (by simp [pair3T_vars, Term.vars]; rcases hv with rfl | rfl <;> omega))
              (by simp [Form.freeVars, consO_vars, Term.vars]; rcases hv with rfl | rfl <;> omega))
            (hGeNF v hv))
      have hOuterHv5 : hv5 ∉ (Form.ex hv0 (.ex hv1 (.ex hv2 (.ex hv3 (.ex hv4
          (.and (.eq (pair3T a b c) (pair3T (consO (.var hv0) (.var hv1)) (consO (.var hv2) (.var hv3)) (.var hv4)))
            (.or (.and (LtO (.var hv0) (.var hv2)) (.eq (.var hv4) (consO (.var hv2) (.var hv3))))
                 (.and (.or (.eq (.var hv0) (.var hv2)) (LtO (.var hv2) (.var hv0)))
                       (.ex hv5 (.and (.eq (.var hv4) (consO (.var hv0) (.var hv5)))
                                      (AddO (.var hv1) (consO (.var hv2) (.var hv3)) (.var hv5)))))))))))).freeVars :=
        not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr
          (not_mem_freeVars_and (by simp [Form.freeVars, pair3T_vars, consO_vars, Term.vars]; exact ⟨termBelow_not_mem ha (by omega), termBelow_not_mem hb (by omega), termBelow_not_mem hc (by omega)⟩)
            (not_mem_freeVars_or (not_mem_freeVars_and (hornDerivable_not_free cmpBody_valid (by simp [pair3T_vars, Term.vars])) (by simp [Form.freeVars, consO_vars, Term.vars]))
              (not_mem_freeVars_and (not_mem_freeVars_or (by simp [Form.freeVars, Term.vars]) (hornDerivable_not_free cmpBody_valid (by simp [pair3T_vars, Term.vars])))
                (not_mem_freeVars_ex_self hv5 _)))))))))))))
      refine exE_as hv5 v5 (andER assumeHead) (allBoundIn_and (allBoundIn_eq _ _ _ _) (addO_boundIn _ _ _)) (by omega)
        (freshInCtx_cons (hGeNF hv5 (Or.inl rfl)) (freshInCtx_cons (hMidNF hv5 (Or.inl rfl))
          (freshInCtx_cons (not_mem_freeVars_ex (Or.inr (hMidNF hv5 (Or.inl rfl))))
            (freshInCtx_cons hOuterHv5 (hΓLow hv5 (by omega))))))
        (allFreeBelow_not_mem hqLow (by omega))
        (freshInCtx_cons (hGeNF v5 (Or.inr rfl)) (freshInCtx_cons (hMidNF v5 (Or.inr rfl))
          (freshInCtx_cons (not_mem_freeVars_ex (Or.inr (hMidNF v5 (Or.inr rfl))))
            (freshInCtx_cons (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (hInnerNF v5 (by omega) hva.2.2.2.2 hvb.2.2.2.2 hvc.2.2.2.2))))))))) hvΓ.2.2.2.2))))
        hvq.2.2.2.2
        (not_mem_freeVars_and (by simp [Form.freeVars, consO_vars, Term.vars]; omega)
          (hornDerivable_not_free addBody_valid (by simp [pair3T_vars, consO_vars, Term.vars]; omega))) ?_
      simp only [form_subst_and, Form.subst, consO_subst, addO_subst (x := hv5) (Or.inl (by omega)), Term.subst, ↓reduceIte,
        show hv4 ≠ hv5 by omega, show v1 ≠ hv5 by omega, show v2 ≠ hv5 by omega, show v3 ≠ hv5 by omega, show v4 ≠ hv5 by omega]
      haveP hAddB := addO_congr (termBelow_var (by omega)) (termBelow_consO (termBelow_var (by omega)) (termBelow_var (by omega))) (termBelow_var (by omega))
        (termBelow_var (by omega)) hb (termBelow_var (by omega))
        (eqRefl _) (eqSymm (andER (andEL (weakHead (weakHead hp))))) (eqRefl _) (andER assumeHead)
      exact cut (andI (andEL (andEL (weakHead (weakHead hp))))
          (andI (andER (andEL (weakHead (weakHead hp))))
            (andI (andEL (weakHead assumeHead))
              (andI (eqTrans (andER (weakHead (weakHead hp))) (andEL assumeHead)) hAddB))))
        (weakSub (fun f hf => by rcases List.mem_cons.mp hf with rfl | hm; exact List.mem_cons_self; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hm)))))) hGe)

theorem addO_total_closed :
    Derives (.all 0 (.all 1 (.imp (IsRawE0 (.var 0)) (.imp (IsRawE0 (.var 1))
      (.ex hv0 (AddO (.var 0) (.var 1) (.var hv0))))))) := by
  let F := Form.all 700 (.imp (IsRawE0 (.var 0)) (.imp (IsRawE0 (.var 700))
    (.ex hv0 (AddO (.var 0) (.var 700) (.var hv0)))))
  have hBF : ValidIndBound F := validIndBound_all ⟨by omega, by omega⟩
    (validIndBound_of_boundIn (allBoundIn_imp (isRawE0_boundIn _) (allBoundIn_imp (isRawE0_boundIn _)
      (allBoundIn_ex (by omega) (by omega) (addO_boundIn _ _ _)))))
  have hF1 : AllFreeBelow 1 F := allFreeBelow_all fun z hz => by
    simp only [Form.freeVars, List.mem_append, Form.ex, List.mem_filter, bne_iff_ne, ne_eq] at hz
    rcases hz with h1 | (h2 | ⟨h3, hne⟩)
    · have := hornDerivable_freeVars rawE0Body_valid _ z h1; simp [Term.vars] at this; omega
    · have := hornDerivable_freeVars rawE0Body_valid _ z h2; simp [Term.vars] at this; omega
    · have := (pair3T_vars _ _ _ z).mp (hornDerivable_freeVars addBody_valid _ z h3)
      simp only [Term.vars, List.mem_singleton] at this; rcases this with rfl | rfl | rfl <;> omega
  have hMain : Derives (.all 0 F) := by
    refine strongInd1 hBF ?_
    have hIHLow := allFreeBelow_IH1 hF1
    refine allI 700 (freshInCtx_cons (allFreeBelow_not_mem (N := 1) hIHLow (by omega)) (freshInCtx_nil _)) (impI (impI ?_))
    have hCtx : ∀ f ∈ [IsRawE0 (.var 700), IsRawE0 (.var 0),
        .all 790 (.imp (.lt (.var 790) (.var 0)) (F.subst 0 (.var 790)))],
        ∀ v, (1 ≤ v ∧ v < 700) ∨ 800 ≤ v → v ∉ f.freeVars := by
      intro f hf v hv; rcases List.mem_cons.mp hf with rfl | h1
      · exact hornDerivable_not_free rawE0Body_valid (by simp [Term.vars]; omega)
      · rcases List.mem_cons.mp h1 with rfl | h2
        · exact hornDerivable_not_free rawE0Body_valid (by simp [Term.vars]; omega)
        · have he := List.mem_singleton.mp h2; subst he; exact allFreeBelow_not_mem (N := 1) hIHLow (by omega)
    have hQnf : ∀ v, (1 ≤ v ∧ v < 700) ∨ 800 ≤ v → v ∉ (Form.ex hv0 (AddO (.var 0) (.var 700) (.var hv0))).freeVars := fun v hv =>
      if h : v = hv0 then h ▸ not_mem_freeVars_ex_self hv0 _
      else not_mem_freeVars_ex (Or.inr (hornDerivable_not_free addBody_valid (by simp [pair3T_vars, Term.vars]; omega)))
    have hQlow : AllFreeBelow 800 (.ex hv0 (AddO (.var 0) (.var 700) (.var hv0))) := allFreeBelow_ex fun z hz => by
      have := (pair3T_vars _ _ _ z).mp (hornDerivable_freeVars addBody_valid _ z hz)
      simp only [Term.vars, List.mem_singleton] at this; rcases this with rfl | rfl | rfl <;> omega
    refine isRawE0_cases 10 11 (termBelow_var (by omega)) (by omega) (by omega) (by omega)
      (fun y hy f hf => hCtx f hf y (Or.inr hy)) hQlow
      (fun f hf => hCtx f hf 10 (Or.inl (by omega))) (fun f hf => hCtx f hf 11 (Or.inl (by omega)))
      (hQnf 10 (Or.inl (by omega))) (hQnf 11 (Or.inl (by omega)))
      (by simp [Term.vars]) (by simp [Term.vars]) (weakHead assumeHead) ?_ ?_
    · refine exI hv0 (.var 700) _ (safe_of_boundIn_below (addO_boundIn _ _ _) (termBelow_var (by omega))) ?_
      simp only [addO_subst (x := hv0) (Or.inl (by omega)), Term.subst, ↓reduceIte,
        show (0 : Nat) ≠ hv0 by omega, show (700 : Nat) ≠ hv0 by omega]
      exact addO_congr (termBelow_zeroO 800) (termBelow_var (by omega)) (termBelow_var (by omega))
        (termBelow_var (by omega)) (termBelow_var (by omega)) (termBelow_var (by omega))
        (eqSymm assumeHead) (eqRefl _) (eqRefl _) (addO_zero_left (termBelow_var (by omega)))
    · have hC1nf : ∀ v, (12 ≤ v ∧ v < 700) ∨ 800 ≤ v →
          v ∉ (Form.and (.eq (.var 0) (consO (.var 10) (.var 11))) (.and (IsRawE0 (.var 10)) (IsRawE0 (.var 11)))).freeVars := fun v hv =>
        not_mem_freeVars_and (by simp [Form.freeVars, consO_vars, Term.vars]; omega)
          (not_mem_freeVars_and (hornDerivable_not_free rawE0Body_valid (by simp [Term.vars]; omega))
            (hornDerivable_not_free rawE0Body_valid (by simp [Term.vars]; omega)))
      refine isRawE0_cases 12 13 (termBelow_var (by omega)) (by omega) (by omega) (by omega)
        (fun y hy => freshInCtx_cons (hC1nf y (Or.inr hy)) (fun f hf => hCtx f hf y (Or.inr hy))) hQlow
        (freshInCtx_cons (hC1nf 12 (Or.inl (by omega))) (fun f hf => hCtx f hf 12 (Or.inl (by omega))))
        (freshInCtx_cons (hC1nf 13 (Or.inl (by omega))) (fun f hf => hCtx f hf 13 (Or.inl (by omega))))
        (hQnf 12 (Or.inl (by omega))) (hQnf 13 (Or.inl (by omega)))
        (by simp [Term.vars]) (by simp [Term.vars]) (weakHead assumeHead) ?_ ?_
      · refine exI hv0 (consO (.var 10) (.var 11)) _
          (safe_of_boundIn_below (addO_boundIn _ _ _) (termBelow_consO (termBelow_var (by omega)) (termBelow_var (by omega)))) ?_
        simp only [addO_subst (x := hv0) (Or.inl (by omega)), Term.subst, ↓reduceIte,
          show (0 : Nat) ≠ hv0 by omega, show (700 : Nat) ≠ hv0 by omega]
        exact addO_congr (termBelow_consO (termBelow_var (by omega)) (termBelow_var (by omega))) (termBelow_zeroO 800)
          (termBelow_consO (termBelow_var (by omega)) (termBelow_var (by omega)))
          (termBelow_var (by omega)) (termBelow_var (by omega)) (termBelow_consO (termBelow_var (by omega)) (termBelow_var (by omega)))
          (eqSymm (andEL (weakHead assumeHead))) (eqSymm assumeHead) (eqRefl _)
          (addO_zero_right (termBelow_var (by omega)) (termBelow_var (by omega)))
      · haveP hTri := ltO_trichotomy (termBelow_var (by omega)) (termBelow_var (by omega))
          (andEL (andER (weakHead assumeHead))) (andEL (andER assumeHead))
        refine orE hTri ?_ ?_
        · refine exI hv0 (.var 700) _ (safe_of_boundIn_below (addO_boundIn _ _ _) (termBelow_var (by omega))) ?_
          simp only [addO_subst (x := hv0) (Or.inl (by omega)), Term.subst, ↓reduceIte,
            show (0 : Nat) ≠ hv0 by omega, show (700 : Nat) ≠ hv0 by omega]
          exact addO_congr (termBelow_consO (termBelow_var (by omega)) (termBelow_var (by omega)))
            (termBelow_consO (termBelow_var (by omega)) (termBelow_var (by omega)))
            (termBelow_consO (termBelow_var (by omega)) (termBelow_var (by omega)))
            (termBelow_var (by omega)) (termBelow_var (by omega)) (termBelow_var (by omega))
            (eqSymm (andEL (weakHead (weakHead assumeHead)))) (eqSymm (andEL (weakHead assumeHead)))
            (eqSymm (andEL (weakHead assumeHead)))
            (addO_cons_lt (termBelow_var (by omega)) (termBelow_var (by omega)) (termBelow_var (by omega)) (termBelow_var (by omega)) assumeHead)
        · haveP hLt := ltRwR (.var 11) (eqSymm (andEL (weakHead (weakHead assumeHead)))) (consO_tail_lt (.var 10) (.var 11))
          haveP hIH := useIH1 hBF (allFreeBelow_mono (by omega) hF1)
            (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead))))) (termBelow_var (by omega)) hLt
          simp only [F, Form.subst, form_subst_ex_ne (show hv0 ≠ 0 by omega),
            isRawE0_subst (x := 0) (Or.inl (by omega)), addO_subst (x := 0) (Or.inl (by omega)),
            Term.subst, ↓reduceIte, show (700 : Nat) ≠ 0 by omega, show hv0 ≠ 0 by omega] at hIH
          haveP hExR := impE (impE (allE_self 700 _ hIH) (andER (andER (weakHead (weakHead assumeHead))))) (weakHead (weakHead (weakHead assumeHead)))
          have hGeNF : ∀ v, v = hv0 ∨ v = 14 →
              v ∉ (Form.or (.eq (.var 10) (.var 12)) (LtO (.var 12) (.var 10))).freeVars := fun v hv =>
            not_mem_freeVars_or (by simp [Form.freeVars, Term.vars]; rcases hv with rfl | rfl <;> omega)
              (hornDerivable_not_free cmpBody_valid (by simp [pair3T_vars, Term.vars]; rcases hv with rfl | rfl <;> omega))
          have hC2nf : ∀ v, v = hv0 ∨ v = 14 →
              v ∉ (Form.and (.eq (.var 700) (consO (.var 12) (.var 13))) (.and (IsRawE0 (.var 12)) (IsRawE0 (.var 13)))).freeVars := fun v hv =>
            not_mem_freeVars_and (by simp [Form.freeVars, consO_vars, Term.vars]; rcases hv with rfl | rfl <;> omega)
              (not_mem_freeVars_and (hornDerivable_not_free rawE0Body_valid (by simp [Term.vars]; rcases hv with rfl | rfl <;> omega))
                (hornDerivable_not_free rawE0Body_valid (by simp [Term.vars]; rcases hv with rfl | rfl <;> omega)))
          refine exE_as hv0 14 hExR (addO_boundIn _ _ _) (by omega)
            (freshInCtx_cons (hGeNF hv0 (Or.inl rfl)) (freshInCtx_cons (hC2nf hv0 (Or.inl rfl))
              (freshInCtx_cons (hC1nf hv0 (Or.inr (by omega))) (fun f hf => hCtx f hf hv0 (Or.inr (by omega))))))
            (not_mem_freeVars_ex_self hv0 _)
            (freshInCtx_cons (hGeNF 14 (Or.inr rfl)) (freshInCtx_cons (hC2nf 14 (Or.inr rfl))
              (freshInCtx_cons (hC1nf 14 (Or.inl (by omega))) (fun f hf => hCtx f hf 14 (Or.inl (by omega))))))
            (hQnf 14 (Or.inl (by omega)))
            (hornDerivable_not_free addBody_valid (by simp [pair3T_vars, Term.vars])) ?_
          simp only [addO_subst (x := hv0) (Or.inl (by omega)), Term.subst, ↓reduceIte,
            show (11 : Nat) ≠ hv0 by omega, show (700 : Nat) ≠ hv0 by omega]
          haveP hAddC := addO_congr (termBelow_var (by omega)) (termBelow_var (by omega)) (termBelow_var (by omega))
            (termBelow_var (by omega)) (termBelow_consO (termBelow_var (by omega)) (termBelow_var (by omega))) (termBelow_var (by omega))
            (eqRefl _) (andEL (weakHead (weakHead assumeHead))) (eqRefl _) assumeHead
          refine exI hv0 (consO (.var 10) (.var 14)) _
            (safe_of_boundIn_below (addO_boundIn _ _ _) (termBelow_consO (termBelow_var (by omega)) (termBelow_var (by omega)))) ?_
          simp only [addO_subst (x := hv0) (Or.inl (by omega)), Term.subst, ↓reduceIte,
            show (0 : Nat) ≠ hv0 by omega, show (700 : Nat) ≠ hv0 by omega]
          exact addO_congr (termBelow_consO (termBelow_var (by omega)) (termBelow_var (by omega)))
            (termBelow_consO (termBelow_var (by omega)) (termBelow_var (by omega)))
            (termBelow_consO (termBelow_var (by omega)) (termBelow_var (by omega)))
            (termBelow_var (by omega)) (termBelow_var (by omega)) (termBelow_consO (termBelow_var (by omega)) (termBelow_var (by omega)))
            (eqSymm (andEL (weakHead (weakHead (weakHead assumeHead))))) (eqSymm (andEL (weakHead (weakHead assumeHead)))) (eqRefl _)
            (addO_cons_ge (termBelow_var (by omega)) (termBelow_var (by omega)) (termBelow_var (by omega))
              (termBelow_var (by omega)) (termBelow_var (by omega)) (weakHead assumeHead) hAddC)
  refine allI 0 (freshInCtx_nil _) (allI 1 (freshInCtx_nil _) ?_)
  have h1 := allE 700 (.var 1) _ (safe_of_boundIn_below (allBoundIn_imp (isRawE0_boundIn _)
    (allBoundIn_imp (isRawE0_boundIn _) (allBoundIn_ex (by omega) (by omega) (addO_boundIn _ _ _)))) (termBelow_var (by omega)))
    (allE_self 0 _ (ofDerives (Γ := []) hMain))
  simp only [Form.subst, form_subst_ex_ne (show hv0 ≠ 700 by omega),
    isRawE0_subst (x := 700) (Or.inl (by omega)), addO_subst (x := 700) (Or.inl (by omega)),
    Term.subst, ↓reduceIte, show (0 : Nat) ≠ 700 by omega, show hv0 ≠ 700 by omega] at h1
  exact h1

theorem addO_total {Γ : List Form} {a b : Term} (ha : TermBelow 800 a) (hb : TermBelow 800 b)
    (h1 : Prov Γ (IsRawE0 a)) (h2 : Prov Γ (IsRawE0 b)) : Prov Γ (.ex hv0 (AddO a b (.var hv0))) := by
  have hi := inst01 (Γ := Γ) addO_total_closed
    (allBoundIn_imp (isRawE0_boundIn _) (allBoundIn_imp (isRawE0_boundIn _) (allBoundIn_ex (by omega) (by omega) (addO_boundIn _ _ _)))) ha hb
  simp only [Form.subst, form_subst_ex_ne (show hv0 ≠ 0 by omega), form_subst_ex_ne (show hv0 ≠ 1 by omega),
    form_subst_ex_ne (show hv0 ≠ 906 by omega), form_subst_ex_ne (show hv0 ≠ 907 by omega),
    isRawE0_subst (x := 0) (Or.inl (by omega)), isRawE0_subst (x := 1) (Or.inl (by omega)),
    isRawE0_subst (x := 906) (Or.inr (by omega)), isRawE0_subst (x := 907) (Or.inr (by omega)),
    addO_subst (x := 0) (Or.inl (by omega)), addO_subst (x := 1) (Or.inl (by omega)),
    addO_subst (x := 906) (Or.inr (by omega)), addO_subst (x := 907) (Or.inr (by omega)),
    Term.subst, ↓reduceIte, show (1 : Nat) ≠ 0 by omega, show (906 : Nat) ≠ 1 by omega, show (907 : Nat) ≠ 906 by omega,
    show hv0 ≠ 0 by omega, show hv0 ≠ 1 by omega, show hv0 ≠ 906 by omega, show hv0 ≠ 907 by omega,
    term_subst_of_not_free a 907 _ (termBelow_not_mem ha (by omega))] at hi
  exact impE (impE hi h1) h2

theorem addO_unique_closed :
    Derives (.all 0 (.all 1 (.all 2 (.all 3 (.imp (AddO (.var 0) (.var 1) (.var 2))
      (.imp (AddO (.var 0) (.var 1) (.var 3)) (.eq (.var 2) (.var 3)))))))) := by
  let F := Form.all 700 (.all 701 (.all 702 (.imp (AddO (.var 0) (.var 700) (.var 701))
    (.imp (AddO (.var 0) (.var 700) (.var 702)) (.eq (.var 701) (.var 702))))))
  have hBF : ValidIndBound F := validIndBound_all ⟨by omega, by omega⟩ (validIndBound_all ⟨by omega, by omega⟩
    (validIndBound_all ⟨by omega, by omega⟩ (validIndBound_of_boundIn
      (allBoundIn_imp (addO_boundIn _ _ _) (allBoundIn_imp (addO_boundIn _ _ _) (allBoundIn_eq _ _ _ _))))))
  have hF1 : AllFreeBelow 1 F := allFreeBelow_all fun z hz => by
    simp only [Form.freeVars, List.mem_filter, List.mem_append, bne_iff_ne, ne_eq] at hz
    rcases hz with ⟨⟨h1 | (h2 | h3), hne702⟩, hne701⟩
    · have := (pair3T_vars _ _ _ z).mp (hornDerivable_freeVars addBody_valid _ z h1)
      simp only [Term.vars, List.mem_singleton] at this; omega
    · have := (pair3T_vars _ _ _ z).mp (hornDerivable_freeVars addBody_valid _ z h2)
      simp only [Term.vars, List.mem_singleton] at this; omega
    · simp only [Term.vars, List.mem_singleton] at h3; rcases h3 with rfl | rfl; exact absurd rfl hne701; exact absurd rfl hne702
  have hMain : Derives (.all 0 F) := by
    refine strongInd1 hBF ?_
    have hIHLow := allFreeBelow_IH1 hF1
    refine allI 700 (freshInCtx_cons (allFreeBelow_not_mem (N := 1) hIHLow (by omega)) (freshInCtx_nil _))
      (allI 701 (freshInCtx_cons (allFreeBelow_not_mem (N := 1) hIHLow (by omega)) (freshInCtx_nil _))
      (allI 702 (freshInCtx_cons (allFreeBelow_not_mem (N := 1) hIHLow (by omega)) (freshInCtx_nil _)) (impI (impI ?_))))
    have hCtx : ∀ f ∈ [AddO (.var 0) (.var 700) (.var 702), AddO (.var 0) (.var 700) (.var 701),
        .all 790 (.imp (.lt (.var 790) (.var 0)) (F.subst 0 (.var 790)))],
        ∀ v, (1 ≤ v ∧ v < 700) ∨ 800 ≤ v → v ∉ f.freeVars := by
      intro f hf v hv; rcases List.mem_cons.mp hf with rfl | h1
      · exact hornDerivable_not_free addBody_valid (by simp [pair3T_vars, Term.vars]; omega)
      · rcases List.mem_cons.mp h1 with rfl | h2
        · exact hornDerivable_not_free addBody_valid (by simp [pair3T_vars, Term.vars]; omega)
        · have he := List.mem_singleton.mp h2; subst he; exact allFreeBelow_not_mem (N := 1) hIHLow (by omega)
    have hQeq : ∀ v, (1 ≤ v ∧ v < 700) ∨ 800 ≤ v → v ∉ (Form.eq (.var 701) (.var 702)).freeVars := fun v hv => by
      simp [Form.freeVars, Term.vars]; omega
    have hQlow : AllFreeBelow 800 (.eq (.var 701) (.var 702)) := allFreeBelow_eq (termBelow_var (by omega)) (termBelow_var (by omega))
    refine addO_cases 10 11 12 13 14 (termBelow_var (by omega)) (termBelow_var (by omega)) (termBelow_var (by omega))
      ⟨by omega, by omega, by omega, by omega, by omega⟩ (fun y hy f hf => hCtx f hf y (Or.inr hy)) hQlow
      ⟨fun f hf => hCtx f hf 10 (Or.inl (by omega)), fun f hf => hCtx f hf 11 (Or.inl (by omega)),
       fun f hf => hCtx f hf 12 (Or.inl (by omega)), fun f hf => hCtx f hf 13 (Or.inl (by omega)), fun f hf => hCtx f hf 14 (Or.inl (by omega))⟩
      ⟨hQeq 10 (Or.inl (by omega)), hQeq 11 (Or.inl (by omega)), hQeq 12 (Or.inl (by omega)), hQeq 13 (Or.inl (by omega)), hQeq 14 (Or.inl (by omega))⟩
      ⟨by simp [Term.vars], by simp [Term.vars], by simp [Term.vars], by simp [Term.vars], by simp [Term.vars]⟩
      ⟨by simp [Term.vars], by simp [Term.vars], by simp [Term.vars], by simp [Term.vars], by simp [Term.vars]⟩
      ⟨by simp [Term.vars], by simp [Term.vars], by simp [Term.vars], by simp [Term.vars], by simp [Term.vars]⟩
      (weakHead assumeHead) ?_ ?_ ?_ ?_
    · -- Case 1: 0 = 0 ∧ 701 = 700
      refine addO_cases 20 21 22 23 24 (termBelow_var (by omega)) (termBelow_var (by omega)) (termBelow_var (by omega))
        ⟨by omega, by omega, by omega, by omega, by omega⟩
        (fun y hy => freshInCtx_cons (by simp [Form.and, Form.freeVars, Term.vars]; omega) (fun f hf => hCtx f hf y (Or.inr hy))) hQlow
        ⟨freshInCtx_cons (by simp [Form.and, Form.freeVars, Term.vars]) (fun f hf => hCtx f hf 20 (Or.inl (by omega))),
         freshInCtx_cons (by simp [Form.and, Form.freeVars, Term.vars]) (fun f hf => hCtx f hf 21 (Or.inl (by omega))),
         freshInCtx_cons (by simp [Form.and, Form.freeVars, Term.vars]) (fun f hf => hCtx f hf 22 (Or.inl (by omega))),
         freshInCtx_cons (by simp [Form.and, Form.freeVars, Term.vars]) (fun f hf => hCtx f hf 23 (Or.inl (by omega))),
         freshInCtx_cons (by simp [Form.and, Form.freeVars, Term.vars]) (fun f hf => hCtx f hf 24 (Or.inl (by omega)))⟩
        ⟨hQeq 20 (Or.inl (by omega)), hQeq 21 (Or.inl (by omega)), hQeq 22 (Or.inl (by omega)), hQeq 23 (Or.inl (by omega)), hQeq 24 (Or.inl (by omega))⟩
        ⟨by simp [Term.vars], by simp [Term.vars], by simp [Term.vars], by simp [Term.vars], by simp [Term.vars]⟩
        ⟨by simp [Term.vars], by simp [Term.vars], by simp [Term.vars], by simp [Term.vars], by simp [Term.vars]⟩
        ⟨by simp [Term.vars], by simp [Term.vars], by simp [Term.vars], by simp [Term.vars], by simp [Term.vars]⟩
        (weakHead assumeHead)
        (eqTrans (andER (weakHead assumeHead)) (eqSymm (andER assumeHead)))
        (botE (negE (consO_ne_zero (.var 20) (.var 21)) (eqTrans (eqSymm (andEL assumeHead)) (andEL (weakHead assumeHead)))))
        (botE (negE (consO_ne_zero (.var 20) (.var 21)) (eqTrans (eqSymm (andEL assumeHead)) (andEL (weakHead assumeHead)))))
        (botE (negE (consO_ne_zero (.var 20) (.var 21)) (eqTrans (eqSymm (andEL assumeHead)) (andEL (weakHead assumeHead)))))
    · -- Case 2: 0 = consO 10 11 ∧ 700 = 0 ∧ 701 = 0
      refine addO_cases 20 21 22 23 24 (termBelow_var (by omega)) (termBelow_var (by omega)) (termBelow_var (by omega))
        ⟨by omega, by omega, by omega, by omega, by omega⟩
        (fun y hy => freshInCtx_cons (by simp [Form.and, Form.freeVars, consO_vars, Term.vars]; omega) (fun f hf => hCtx f hf y (Or.inr hy))) hQlow
        ⟨freshInCtx_cons (by simp [Form.and, Form.freeVars, consO_vars, Term.vars]) (fun f hf => hCtx f hf 20 (Or.inl (by omega))),
         freshInCtx_cons (by simp [Form.and, Form.freeVars, consO_vars, Term.vars]) (fun f hf => hCtx f hf 21 (Or.inl (by omega))),
         freshInCtx_cons (by simp [Form.and, Form.freeVars, consO_vars, Term.vars]) (fun f hf => hCtx f hf 22 (Or.inl (by omega))),
         freshInCtx_cons (by simp [Form.and, Form.freeVars, consO_vars, Term.vars]) (fun f hf => hCtx f hf 23 (Or.inl (by omega))),
         freshInCtx_cons (by simp [Form.and, Form.freeVars, consO_vars, Term.vars]) (fun f hf => hCtx f hf 24 (Or.inl (by omega)))⟩
        ⟨hQeq 20 (Or.inl (by omega)), hQeq 21 (Or.inl (by omega)), hQeq 22 (Or.inl (by omega)), hQeq 23 (Or.inl (by omega)), hQeq 24 (Or.inl (by omega))⟩
        ⟨by simp [Term.vars], by simp [Term.vars], by simp [Term.vars], by simp [Term.vars], by simp [Term.vars]⟩
        ⟨by simp [Term.vars], by simp [Term.vars], by simp [Term.vars], by simp [Term.vars], by simp [Term.vars]⟩
        ⟨by simp [Term.vars], by simp [Term.vars], by simp [Term.vars], by simp [Term.vars], by simp [Term.vars]⟩
        (weakHead assumeHead)
        (botE (negE (consO_ne_zero (.var 10) (.var 11)) (eqTrans (eqSymm (andEL (weakHead assumeHead))) (andEL assumeHead))))
        (eqTrans (andER (andER (weakHead assumeHead))) (eqSymm (andER (andER assumeHead))))
        (botE (negE (consO_ne_zero (.var 22) (.var 23)) (eqTrans (eqSymm (andEL (andER assumeHead))) (andEL (andER (weakHead assumeHead))))))
        (botE (negE (consO_ne_zero (.var 22) (.var 23)) (eqTrans (eqSymm (andEL (andER assumeHead))) (andEL (andER (weakHead assumeHead))))))
    · -- Case 3: 0 = consO 10 11, 700 = consO 12 13, LtO 10 12, 701 = 700
      have hC3nf : ∀ v, (20 ≤ v ∧ v < 700) ∨ 800 ≤ v →
          v ∉ (Form.and (.eq (.var 0) (consO (.var 10) (.var 11)))
                (.and (.eq (.var 700) (consO (.var 12) (.var 13))) (.and (LtO (.var 10) (.var 12)) (.eq (.var 701) (.var 700))))).freeVars := fun v hv =>
        not_mem_freeVars_and (by simp [Form.freeVars, consO_vars, Term.vars]; omega)
          (not_mem_freeVars_and (by simp [Form.freeVars, consO_vars, Term.vars]; omega)
            (not_mem_freeVars_and (hornDerivable_not_free cmpBody_valid (by simp [pair3T_vars, Term.vars]; omega))
              (by simp [Form.freeVars, Term.vars]; omega)))
      refine addO_cases 20 21 22 23 24 (termBelow_var (by omega)) (termBelow_var (by omega)) (termBelow_var (by omega))
        ⟨by omega, by omega, by omega, by omega, by omega⟩
        (fun y hy => freshInCtx_cons (hC3nf y (Or.inr hy)) (fun f hf => hCtx f hf y (Or.inr hy))) hQlow
        ⟨freshInCtx_cons (hC3nf 20 (Or.inl (by omega))) (fun f hf => hCtx f hf 20 (Or.inl (by omega))),
         freshInCtx_cons (hC3nf 21 (Or.inl (by omega))) (fun f hf => hCtx f hf 21 (Or.inl (by omega))),
         freshInCtx_cons (hC3nf 22 (Or.inl (by omega))) (fun f hf => hCtx f hf 22 (Or.inl (by omega))),
         freshInCtx_cons (hC3nf 23 (Or.inl (by omega))) (fun f hf => hCtx f hf 23 (Or.inl (by omega))),
         freshInCtx_cons (hC3nf 24 (Or.inl (by omega))) (fun f hf => hCtx f hf 24 (Or.inl (by omega)))⟩
        ⟨hQeq 20 (Or.inl (by omega)), hQeq 21 (Or.inl (by omega)), hQeq 22 (Or.inl (by omega)), hQeq 23 (Or.inl (by omega)), hQeq 24 (Or.inl (by omega))⟩
        ⟨by simp [Term.vars], by simp [Term.vars], by simp [Term.vars], by simp [Term.vars], by simp [Term.vars]⟩
        ⟨by simp [Term.vars], by simp [Term.vars], by simp [Term.vars], by simp [Term.vars], by simp [Term.vars]⟩
        ⟨by simp [Term.vars], by simp [Term.vars], by simp [Term.vars], by simp [Term.vars], by simp [Term.vars]⟩
        (weakHead assumeHead)
        (botE (negE (consO_ne_zero (.var 10) (.var 11)) (eqTrans (eqSymm (andEL (weakHead assumeHead))) (andEL assumeHead))))
        (botE (negE (consO_ne_zero (.var 12) (.var 13)) (eqTrans (eqSymm (andEL (andER (weakHead assumeHead)))) (andEL (andER assumeHead)))))
        (eqTrans (andER (andER (andER (weakHead assumeHead)))) (eqSymm (andER (andER (andER assumeHead))))) ?_
      haveP hEqA := consO_inj (eqTrans (eqSymm (andEL assumeHead)) (andEL (weakHead assumeHead)))
      haveP hEqB := consO_inj (eqTrans (eqSymm (andEL (andER assumeHead))) (andEL (andER (weakHead assumeHead))))
      haveP hLt := cmpO_congr (termBelow_var (by omega)) (termBelow_var (by omega)) (termBelow_zero 800)
        (termBelow_var (by omega)) (termBelow_var (by omega)) (termBelow_zero 800)
        (eqSymm (andEL hEqA)) (eqSymm (andEL hEqB)) (eqRefl .zero) (andEL (andER (andER (weakHead assumeHead))))
      refine orE (andEL (andER (andER assumeHead))) ?_ ?_
      · exact botE (negE (ltO_ne (termBelow_var (by omega)) (termBelow_var (by omega)) (weakHead hLt)) assumeHead)
      · exact botE (negE (ltO_asym (termBelow_var (by omega)) (termBelow_var (by omega)) (weakHead hLt)) assumeHead)
    · -- Case 4: 0 = consO 10 11, 700 = consO 12 13, 12 ≤ 10, 701 = consO 10 14, AddO 11 700 14
      have hC4nf : ∀ v, (20 ≤ v ∧ v < 700) ∨ 800 ≤ v →
          v ∉ (Form.and (.eq (.var 0) (consO (.var 10) (.var 11)))
                (.and (.eq (.var 700) (consO (.var 12) (.var 13)))
                (.and (.or (.eq (.var 10) (.var 12)) (LtO (.var 12) (.var 10)))
                (.and (.eq (.var 701) (consO (.var 10) (.var 14))) (AddO (.var 11) (.var 700) (.var 14)))))).freeVars := fun v hv =>
        not_mem_freeVars_and (by simp [Form.freeVars, consO_vars, Term.vars]; omega)
          (not_mem_freeVars_and (by simp [Form.freeVars, consO_vars, Term.vars]; omega)
            (not_mem_freeVars_and (not_mem_freeVars_or (by simp [Form.freeVars, Term.vars]; omega)
                (hornDerivable_not_free cmpBody_valid (by simp [pair3T_vars, Term.vars]; omega)))
              (not_mem_freeVars_and (by simp [Form.freeVars, consO_vars, Term.vars]; omega)
                (hornDerivable_not_free addBody_valid (by simp [pair3T_vars, Term.vars]; omega)))))
      refine addO_cases 20 21 22 23 24 (termBelow_var (by omega)) (termBelow_var (by omega)) (termBelow_var (by omega))
        ⟨by omega, by omega, by omega, by omega, by omega⟩
        (fun y hy => freshInCtx_cons (hC4nf y (Or.inr hy)) (fun f hf => hCtx f hf y (Or.inr hy))) hQlow
        ⟨freshInCtx_cons (hC4nf 20 (Or.inl (by omega))) (fun f hf => hCtx f hf 20 (Or.inl (by omega))),
         freshInCtx_cons (hC4nf 21 (Or.inl (by omega))) (fun f hf => hCtx f hf 21 (Or.inl (by omega))),
         freshInCtx_cons (hC4nf 22 (Or.inl (by omega))) (fun f hf => hCtx f hf 22 (Or.inl (by omega))),
         freshInCtx_cons (hC4nf 23 (Or.inl (by omega))) (fun f hf => hCtx f hf 23 (Or.inl (by omega))),
         freshInCtx_cons (hC4nf 24 (Or.inl (by omega))) (fun f hf => hCtx f hf 24 (Or.inl (by omega)))⟩
        ⟨hQeq 20 (Or.inl (by omega)), hQeq 21 (Or.inl (by omega)), hQeq 22 (Or.inl (by omega)), hQeq 23 (Or.inl (by omega)), hQeq 24 (Or.inl (by omega))⟩
        ⟨by simp [Term.vars], by simp [Term.vars], by simp [Term.vars], by simp [Term.vars], by simp [Term.vars]⟩
        ⟨by simp [Term.vars], by simp [Term.vars], by simp [Term.vars], by simp [Term.vars], by simp [Term.vars]⟩
        ⟨by simp [Term.vars], by simp [Term.vars], by simp [Term.vars], by simp [Term.vars], by simp [Term.vars]⟩
        (weakHead assumeHead)
        (botE (negE (consO_ne_zero (.var 10) (.var 11)) (eqTrans (eqSymm (andEL (weakHead assumeHead))) (andEL assumeHead))))
        (botE (negE (consO_ne_zero (.var 12) (.var 13)) (eqTrans (eqSymm (andEL (andER (weakHead assumeHead)))) (andEL (andER assumeHead))))) ?_ ?_
      · haveP hEqA := consO_inj (eqTrans (eqSymm (andEL assumeHead)) (andEL (weakHead assumeHead)))
        haveP hEqB := consO_inj (eqTrans (eqSymm (andEL (andER assumeHead))) (andEL (andER (weakHead assumeHead))))
        haveP hLt := cmpO_congr (termBelow_var (by omega)) (termBelow_var (by omega)) (termBelow_zero 800)
          (termBelow_var (by omega)) (termBelow_var (by omega)) (termBelow_zero 800)
          (andEL hEqA) (andEL hEqB) (eqRefl .zero) (andEL (andER (andER assumeHead)))
        refine orE (andEL (andER (andER (weakHead assumeHead)))) ?_ ?_
        · exact botE (negE (ltO_ne (termBelow_var (by omega)) (termBelow_var (by omega)) (weakHead hLt)) assumeHead)
        · exact botE (negE (ltO_asym (termBelow_var (by omega)) (termBelow_var (by omega)) (weakHead hLt)) assumeHead)
      · haveP hEqA := consO_inj (eqTrans (eqSymm (andEL assumeHead)) (andEL (weakHead assumeHead)))
        haveP hLt := ltRwR (.var 11) (eqSymm (andEL (weakHead assumeHead))) (consO_tail_lt (.var 10) (.var 11))
        haveP hIH := useIH1 hBF (allFreeBelow_mono (by omega) hF1) (weakHead (weakHead (weakHead (weakHead assumeHead)))) (termBelow_var (by omega)) hLt
        simp only [F, Form.subst, addO_subst (x := 0) (Or.inl (by omega)), Term.subst, ↓reduceIte,
          show (700 : Nat) ≠ 0 by omega, show (701 : Nat) ≠ 0 by omega, show (702 : Nat) ≠ 0 by omega] at hIH
        haveP hIH1 := allE 701 (.var 14) _ (validIndBound_safe_below (validIndBound_all ⟨by omega, by omega⟩
          (validIndBound_of_boundIn (allBoundIn_imp (addO_boundIn _ _ _) (allBoundIn_imp (addO_boundIn _ _ _) (allBoundIn_eq _ _ _ _)))))
          (termBelow_var (by omega))) (allE_self 700 _ hIH)
        simp only [Form.subst, addO_subst (x := 701) (Or.inl (by omega)), Term.subst, ↓reduceIte,
          show (702 : Nat) ≠ 701 by omega, show (11 : Nat) ≠ 701 by omega, show (700 : Nat) ≠ 701 by omega] at hIH1
        haveP hIH2 := allE 702 (.var 24) _ (safe_of_boundIn_below (allBoundIn_imp (addO_boundIn _ _ _)
          (allBoundIn_imp (addO_boundIn _ _ _) (allBoundIn_eq _ _ _ _))) (termBelow_var (by omega))) hIH1
        simp only [Form.subst, addO_subst (x := 702) (Or.inl (by omega)), Term.subst, ↓reduceIte,
          show (11 : Nat) ≠ 702 by omega, show (700 : Nat) ≠ 702 by omega, show (14 : Nat) ≠ 702 by omega] at hIH2
        haveP hAdd2 := addO_congr (termBelow_var (by omega)) (termBelow_var (by omega)) (termBelow_var (by omega))
          (termBelow_var (by omega)) (termBelow_var (by omega)) (termBelow_var (by omega))
          (andER hEqA) (eqRefl _) (eqRefl _) (andER (andER (andER (andER assumeHead))))
        haveP h14_24 := impE (impE hIH2 (andER (andER (andER (andER (weakHead assumeHead)))))) hAdd2
        exact eqTrans (andEL (andER (andER (andER (weakHead assumeHead)))))
          (eqTrans (consO_congr (eqSymm (andEL hEqA)) h14_24) (eqSymm (andEL (andER (andER (andER assumeHead))))))
  refine allI 0 (freshInCtx_nil _) (allI 1 (freshInCtx_nil _) (allI 2 (freshInCtx_nil _) (allI 3 (freshInCtx_nil _) ?_)))
  have h1 := allE 700 (.var 1) _ (validIndBound_safe_below (validIndBound_all ⟨by omega, by omega⟩
    (validIndBound_all ⟨by omega, by omega⟩ (validIndBound_of_boundIn (allBoundIn_imp (addO_boundIn _ _ _)
      (allBoundIn_imp (addO_boundIn _ _ _) (allBoundIn_eq _ _ _ _)))))) (termBelow_var (by omega))) (allE_self 0 _ (ofDerives (Γ := []) hMain))
  simp only [Form.subst, addO_subst (x := 700) (Or.inl (by omega)), Term.subst, ↓reduceIte,
    show (701 : Nat) ≠ 700 by omega, show (702 : Nat) ≠ 700 by omega, show (0 : Nat) ≠ 700 by omega] at h1
  have h2 := allE 701 (.var 2) _ (validIndBound_safe_below (validIndBound_all ⟨by omega, by omega⟩
    (validIndBound_of_boundIn (allBoundIn_imp (addO_boundIn _ _ _) (allBoundIn_imp (addO_boundIn _ _ _) (allBoundIn_eq _ _ _ _)))))
    (termBelow_var (by omega))) h1
  simp only [Form.subst, addO_subst (x := 701) (Or.inl (by omega)), Term.subst, ↓reduceIte,
    show (702 : Nat) ≠ 701 by omega, show (0 : Nat) ≠ 701 by omega, show (1 : Nat) ≠ 701 by omega] at h2
  have h3 := allE 702 (.var 3) _ (safe_of_boundIn_below (allBoundIn_imp (addO_boundIn _ _ _)
    (allBoundIn_imp (addO_boundIn _ _ _) (allBoundIn_eq _ _ _ _))) (termBelow_var (by omega))) h2
  simp only [Form.subst, addO_subst (x := 702) (Or.inl (by omega)), Term.subst, ↓reduceIte,
    show (0 : Nat) ≠ 702 by omega, show (1 : Nat) ≠ 702 by omega, show (2 : Nat) ≠ 702 by omega] at h3
  exact h3

theorem addO_unique {Γ : List Form} {a b c1 c2 : Term}
    (ha : TermBelow 800 a) (hb : TermBelow 800 b) (hc1 : TermBelow 800 c1) (hc2 : TermBelow 800 c2)
    (h1 : Prov Γ (AddO a b c1)) (h2 : Prov Γ (AddO a b c2)) : Prov Γ (.eq c1 c2) := by
  have hi := inst0123 (Γ := Γ) addO_unique_closed
    (allBoundIn_imp (addO_boundIn _ _ _) (allBoundIn_imp (addO_boundIn _ _ _) (allBoundIn_eq _ _ _ _))) ha hb hc1 hc2
  simp only [Form.subst,
    addO_subst (x := 0) (Or.inl (by omega)), addO_subst (x := 1) (Or.inl (by omega)),
    addO_subst (x := 2) (Or.inl (by omega)), addO_subst (x := 3) (Or.inl (by omega)),
    addO_subst (x := 906) (Or.inr (by omega)), addO_subst (x := 907) (Or.inr (by omega)),
    addO_subst (x := 908) (Or.inr (by omega)), addO_subst (x := 909) (Or.inr (by omega)),
    Term.subst, ↓reduceIte,
    show (1 : Nat) ≠ 0 by omega, show (2 : Nat) ≠ 0 by omega, show (3 : Nat) ≠ 0 by omega,
    show (2 : Nat) ≠ 1 by omega, show (3 : Nat) ≠ 1 by omega, show (3 : Nat) ≠ 2 by omega,
    show (906 : Nat) ≠ 1 by omega, show (906 : Nat) ≠ 2 by omega, show (906 : Nat) ≠ 3 by omega,
    show (907 : Nat) ≠ 2 by omega, show (907 : Nat) ≠ 3 by omega, show (908 : Nat) ≠ 3 by omega,
    show (907 : Nat) ≠ 906 by omega, show (908 : Nat) ≠ 906 by omega, show (909 : Nat) ≠ 906 by omega,
    show (908 : Nat) ≠ 907 by omega, show (909 : Nat) ≠ 907 by omega, show (909 : Nat) ≠ 908 by omega,
    term_subst_of_not_free a 907 _ (termBelow_not_mem ha (by omega)),
    term_subst_of_not_free a 908 _ (termBelow_not_mem ha (by omega)),
    term_subst_of_not_free a 909 _ (termBelow_not_mem ha (by omega)),
    term_subst_of_not_free b 908 _ (termBelow_not_mem hb (by omega)),
    term_subst_of_not_free b 909 _ (termBelow_not_mem hb (by omega)),
    term_subst_of_not_free c1 909 _ (termBelow_not_mem hc1 (by omega))] at hi
  exact impE (impE hi h1) h2

theorem addO_isCNF_closed :
    Derives (.all 0 (.all 1 (.all 2 (.imp (IsCNF (.var 0)) (.imp (IsCNF (.var 1))
      (.imp (AddO (.var 0) (.var 1) (.var 2)) (IsCNF (.var 2)))))))) := by
  let F := Form.all 700 (.all 701 (.imp (IsCNF (.var 0)) (.imp (IsCNF (.var 700))
    (.imp (AddO (.var 0) (.var 700) (.var 701)) (IsCNF (.var 701))))))
  have hBF : ValidIndBound F := validIndBound_all ⟨by omega, by omega⟩ (validIndBound_all ⟨by omega, by omega⟩
    (validIndBound_of_boundIn (allBoundIn_imp (isCNF_boundIn _) (allBoundIn_imp (isCNF_boundIn _)
      (allBoundIn_imp (addO_boundIn _ _ _) (isCNF_boundIn _))))))
  have hF1 : AllFreeBelow 1 F := allFreeBelow_all fun z hz => by
    simp only [Form.freeVars, List.mem_filter, List.mem_append, bne_iff_ne, ne_eq] at hz
    rcases hz with ⟨h1 | (h2 | (h3 | h4)), hne701⟩
    · have := hornDerivable_freeVars isCNFBody_valid _ z h1; simp [Term.vars] at this; omega
    · have := hornDerivable_freeVars isCNFBody_valid _ z h2; simp [Term.vars] at this; omega
    · have := (pair3T_vars _ _ _ z).mp (hornDerivable_freeVars addBody_valid _ z h3)
      simp only [Term.vars, List.mem_singleton] at this; rcases this with rfl | rfl | rfl <;> omega
    · have := hornDerivable_freeVars isCNFBody_valid _ z h4; simp [Term.vars] at this; exact absurd this hne701
  have hMain : Derives (.all 0 F) := by
    refine strongInd1 hBF ?_
    have hIHLow := allFreeBelow_IH1 hF1
    refine allI 700 (freshInCtx_cons (allFreeBelow_not_mem (N := 1) hIHLow (by omega)) (freshInCtx_nil _))
      (allI 701 (freshInCtx_cons (allFreeBelow_not_mem (N := 1) hIHLow (by omega)) (freshInCtx_nil _)) (impI (impI (impI ?_))))
    have hCtx : ∀ f ∈ [AddO (.var 0) (.var 700) (.var 701), IsCNF (.var 700), IsCNF (.var 0),
        .all 790 (.imp (.lt (.var 790) (.var 0)) (F.subst 0 (.var 790)))],
        ∀ v, (1 ≤ v ∧ v < 700) ∨ 800 ≤ v → v ∉ f.freeVars := by
      intro f hf v hv; rcases List.mem_cons.mp hf with rfl | h1
      · exact hornDerivable_not_free addBody_valid (by simp [pair3T_vars, Term.vars]; omega)
      · rcases List.mem_cons.mp h1 with rfl | h2
        · exact hornDerivable_not_free isCNFBody_valid (by simp [Term.vars]; omega)
        · rcases List.mem_cons.mp h2 with rfl | h3
          · exact hornDerivable_not_free isCNFBody_valid (by simp [Term.vars]; omega)
          · have he := List.mem_singleton.mp h3; subst he; exact allFreeBelow_not_mem (N := 1) hIHLow (by omega)
    have hQnf : ∀ v, (1 ≤ v ∧ v < 700) ∨ 800 ≤ v → v ∉ (IsCNF (.var 701)).freeVars := fun v hv =>
      hornDerivable_not_free isCNFBody_valid (by simp [Term.vars]; omega)
    have hQlow : AllFreeBelow 800 (IsCNF (.var 701)) := allFreeBelow_horn isCNFBody_valid (termBelow_var (by omega))
    refine addO_cases 10 11 12 13 14 (termBelow_var (by omega)) (termBelow_var (by omega)) (termBelow_var (by omega))
      ⟨by omega, by omega, by omega, by omega, by omega⟩ (fun y hy f hf => hCtx f hf y (Or.inr hy)) hQlow
      ⟨fun f hf => hCtx f hf 10 (Or.inl (by omega)), fun f hf => hCtx f hf 11 (Or.inl (by omega)),
       fun f hf => hCtx f hf 12 (Or.inl (by omega)), fun f hf => hCtx f hf 13 (Or.inl (by omega)), fun f hf => hCtx f hf 14 (Or.inl (by omega))⟩
      ⟨hQnf 10 (Or.inl (by omega)), hQnf 11 (Or.inl (by omega)), hQnf 12 (Or.inl (by omega)), hQnf 13 (Or.inl (by omega)), hQnf 14 (Or.inl (by omega))⟩
      ⟨by simp [Term.vars], by simp [Term.vars], by simp [Term.vars], by simp [Term.vars], by simp [Term.vars]⟩
      ⟨by simp [Term.vars], by simp [Term.vars], by simp [Term.vars], by simp [Term.vars], by simp [Term.vars]⟩
      ⟨by simp [Term.vars], by simp [Term.vars], by simp [Term.vars], by simp [Term.vars], by simp [Term.vars]⟩
      assumeHead
      (isCNF_congr (termBelow_var (by omega)) (termBelow_var (by omega)) (eqSymm (andER assumeHead)) (weakHead (weakHead assumeHead)))
      (isCNF_congr (termBelow_var (by omega)) (termBelow_var (by omega)) (eqSymm (andER (andER assumeHead))) (weakHead (weakHead (weakHead assumeHead))))
      (isCNF_congr (termBelow_var (by omega)) (termBelow_var (by omega)) (eqSymm (andER (andER (andER assumeHead)))) (weakHead (weakHead assumeHead))) ?_
    -- Case 4: 0 = consO 10 11, 700 = consO 12 13, 12 ≤ 10, 701 = consO 10 14, AddO 11 700 14
    haveP hCNF0 := isCNF_congr (termBelow_var (by omega)) (termBelow_consO (termBelow_var (by omega)) (termBelow_var (by omega)))
      (andEL assumeHead) (weakHead (weakHead (weakHead assumeHead)))
    haveP hCNF10_11 := isCNF_cons_inv (termBelow_var (by omega)) (termBelow_var (by omega)) hCNF0
    haveP hLt := ltRwR (.var 11) (eqSymm (andEL assumeHead)) (consO_tail_lt (.var 10) (.var 11))
    haveP hIH := useIH1 hBF (allFreeBelow_mono (by omega) hF1) (weakHead (weakHead (weakHead (weakHead assumeHead)))) (termBelow_var (by omega)) hLt
    simp only [F, Form.subst, isCNF_subst (x := 0) (Or.inl (by omega)), addO_subst (x := 0) (Or.inl (by omega)),
      Term.subst, ↓reduceIte, show (700 : Nat) ≠ 0 by omega, show (701 : Nat) ≠ 0 by omega] at hIH
    haveP hIH1 := allE 701 (.var 14) _ (safe_of_boundIn_below (allBoundIn_imp (isCNF_boundIn _) (allBoundIn_imp (isCNF_boundIn _)
      (allBoundIn_imp (addO_boundIn _ _ _) (isCNF_boundIn _)))) (termBelow_var (by omega))) (allE_self 700 _ hIH)
    simp only [Form.subst, isCNF_subst (x := 701) (Or.inl (by omega)), addO_subst (x := 701) (Or.inl (by omega)),
      Term.subst, ↓reduceIte, show (11 : Nat) ≠ 701 by omega, show (700 : Nat) ≠ 701 by omega] at hIH1
    haveP hCNF14 := impE (impE (impE hIH1 (andER hCNF10_11)) (weakHead (weakHead assumeHead))) (andER (andER (andER (andER assumeHead))))
    -- Now case split on AddO 11 700 14 to get 14 = 0 or head(14) ≤ 10!
    have hC4nf : ∀ v, (20 ≤ v ∧ v < 700) ∨ 800 ≤ v →
        v ∉ (Form.and (.eq (.var 0) (consO (.var 10) (.var 11)))
              (.and (.eq (.var 700) (consO (.var 12) (.var 13)))
              (.and (.or (.eq (.var 10) (.var 12)) (LtO (.var 12) (.var 10)))
              (.and (.eq (.var 701) (consO (.var 10) (.var 14))) (AddO (.var 11) (.var 700) (.var 14)))))).freeVars := fun v hv =>
      not_mem_freeVars_and (by simp [Form.freeVars, consO_vars, Term.vars]; omega)
        (not_mem_freeVars_and (by simp [Form.freeVars, consO_vars, Term.vars]; omega)
          (not_mem_freeVars_and (not_mem_freeVars_or (by simp [Form.freeVars, Term.vars]; omega)
              (hornDerivable_not_free cmpBody_valid (by simp [pair3T_vars, Term.vars]; omega)))
            (not_mem_freeVars_and (by simp [Form.freeVars, consO_vars, Term.vars]; omega)
              (hornDerivable_not_free addBody_valid (by simp [pair3T_vars, Term.vars]; omega)))))
    refine addO_cases 20 21 22 23 24 (termBelow_var (by omega)) (termBelow_var (by omega)) (termBelow_var (by omega))
      ⟨by omega, by omega, by omega, by omega, by omega⟩
      (fun y hy => freshInCtx_cons (hC4nf y (Or.inr hy)) (fun f hf => hCtx f hf y (Or.inr hy))) hQlow
      ⟨freshInCtx_cons (hC4nf 20 (Or.inl (by omega))) (fun f hf => hCtx f hf 20 (Or.inl (by omega))),
       freshInCtx_cons (hC4nf 21 (Or.inl (by omega))) (fun f hf => hCtx f hf 21 (Or.inl (by omega))),
       freshInCtx_cons (hC4nf 22 (Or.inl (by omega))) (fun f hf => hCtx f hf 22 (Or.inl (by omega))),
       freshInCtx_cons (hC4nf 23 (Or.inl (by omega))) (fun f hf => hCtx f hf 23 (Or.inl (by omega))),
       freshInCtx_cons (hC4nf 24 (Or.inl (by omega))) (fun f hf => hCtx f hf 24 (Or.inl (by omega)))⟩
      ⟨hQnf 20 (Or.inl (by omega)), hQnf 21 (Or.inl (by omega)), hQnf 22 (Or.inl (by omega)), hQnf 23 (Or.inl (by omega)), hQnf 24 (Or.inl (by omega))⟩
      ⟨by simp [Term.vars], by simp [Term.vars], by simp [Term.vars], by simp [Term.vars], by simp [Term.vars]⟩
      ⟨by simp [Term.vars], by simp [Term.vars], by simp [Term.vars], by simp [Term.vars], by simp [Term.vars]⟩
      ⟨by simp [Term.vars], by simp [Term.vars], by simp [Term.vars], by simp [Term.vars], by simp [Term.vars]⟩
      (andER (andER (andER (andER assumeHead)))) ?_ ?_ ?_ ?_
    · -- 11 = 0 ∧ 14 = 700 = consO 12 13: head is 12 ≤ 10!
      haveP h14 := eqTrans (andER assumeHead) (andEL (andER (weakHead assumeHead)))
      exact isCNF_congr (termBelow_consO (termBelow_var (by omega)) (termBelow_consO (termBelow_var (by omega)) (termBelow_var (by omega))))
        (termBelow_var (by omega)) (eqTrans (consO_congr (eqRefl _) (eqSymm h14)) (eqSymm (andEL (andER (andER (andER (weakHead assumeHead)))))))
        (isCNF_cons_cons (termBelow_var (by omega)) (termBelow_var (by omega)) (termBelow_var (by omega))
          (andEL (andER (andER (weakHead assumeHead)))) (andEL (weakHead hCNF10_11))
          (isCNF_congr (termBelow_var (by omega)) (termBelow_consO (termBelow_var (by omega)) (termBelow_var (by omega))) h14 (weakHead hCNF14)))
    · -- 700 = 0 contradicts 700 = consO 12 13
      exact botE (negE (consO_ne_zero (.var 12) (.var 13)) (eqTrans (eqSymm (andEL (andER (weakHead assumeHead)))) (andEL (andER assumeHead))))
    · -- 14 = 700 = consO 12 13
      haveP h14 := eqTrans (andER (andER (andER assumeHead))) (andEL (andER (weakHead assumeHead)))
      exact isCNF_congr (termBelow_consO (termBelow_var (by omega)) (termBelow_consO (termBelow_var (by omega)) (termBelow_var (by omega))))
        (termBelow_var (by omega)) (eqTrans (consO_congr (eqRefl _) (eqSymm h14)) (eqSymm (andEL (andER (andER (andER (weakHead assumeHead)))))))
        (isCNF_cons_cons (termBelow_var (by omega)) (termBelow_var (by omega)) (termBelow_var (by omega))
          (andEL (andER (andER (weakHead assumeHead)))) (andEL (weakHead hCNF10_11))
          (isCNF_congr (termBelow_var (by omega)) (termBelow_consO (termBelow_var (by omega)) (termBelow_var (by omega))) h14 (weakHead hCNF14)))
    · -- 11 = consO 20 21, 14 = consO 20 24: since IsCNF (consO 10 (consO 20 21)), 20 ≤ 10!
      haveP hCNF_cc := isCNF_congr (termBelow_consO (termBelow_var (by omega)) (termBelow_var (by omega)))
        (termBelow_consO (termBelow_var (by omega)) (termBelow_consO (termBelow_var (by omega)) (termBelow_var (by omega))))
        (consO_congr (eqRefl _) (andEL assumeHead)) (weakHead hCNF0)
      haveP h20_le_10 := isCNF_cons_cons_inv (termBelow_var (by omega)) (termBelow_var (by omega)) (termBelow_var (by omega)) hCNF_cc
      haveP h14 := andEL (andER (andER (andER assumeHead)))
      exact isCNF_congr (termBelow_consO (termBelow_var (by omega)) (termBelow_consO (termBelow_var (by omega)) (termBelow_var (by omega))))
        (termBelow_var (by omega)) (eqTrans (consO_congr (eqRefl _) (eqSymm h14)) (eqSymm (andEL (andER (andER (andER (weakHead assumeHead)))))))
        (isCNF_cons_cons (termBelow_var (by omega)) (termBelow_var (by omega)) (termBelow_var (by omega))
          h20_le_10 (andEL (weakHead hCNF10_11))
          (isCNF_congr (termBelow_var (by omega)) (termBelow_consO (termBelow_var (by omega)) (termBelow_var (by omega))) h14 (weakHead hCNF14)))
  refine allI 0 (freshInCtx_nil _) (allI 1 (freshInCtx_nil _) (allI 2 (freshInCtx_nil _) ?_))
  have h1 := allE 700 (.var 1) _ (validIndBound_safe_below (validIndBound_all ⟨by omega, by omega⟩
    (validIndBound_of_boundIn (allBoundIn_imp (isCNF_boundIn _) (allBoundIn_imp (isCNF_boundIn _)
      (allBoundIn_imp (addO_boundIn _ _ _) (isCNF_boundIn _)))))) (termBelow_var (by omega))) (allE_self 0 _ (ofDerives (Γ := []) hMain))
  simp only [Form.subst, isCNF_subst (x := 700) (Or.inl (by omega)), addO_subst (x := 700) (Or.inl (by omega)),
    Term.subst, ↓reduceIte, show (701 : Nat) ≠ 700 by omega, show (0 : Nat) ≠ 700 by omega] at h1
  have h2 := allE 701 (.var 2) _ (safe_of_boundIn_below (allBoundIn_imp (isCNF_boundIn _) (allBoundIn_imp (isCNF_boundIn _)
    (allBoundIn_imp (addO_boundIn _ _ _) (isCNF_boundIn _)))) (termBelow_var (by omega))) h1
  simp only [Form.subst, isCNF_subst (x := 701) (Or.inl (by omega)), addO_subst (x := 701) (Or.inl (by omega)),
    Term.subst, ↓reduceIte, show (0 : Nat) ≠ 701 by omega, show (1 : Nat) ≠ 701 by omega] at h2
  exact h2

theorem addO_isCNF {Γ : List Form} {a b c : Term}
    (ha : TermBelow 800 a) (hb : TermBelow 800 b) (hc : TermBelow 800 c)
    (h1 : Prov Γ (IsCNF a)) (h2 : Prov Γ (IsCNF b)) (hadd : Prov Γ (AddO a b c)) :
    Prov Γ (IsCNF c) := by
  have hi := inst012 (Γ := Γ) addO_isCNF_closed
    (allBoundIn_imp (isCNF_boundIn _) (allBoundIn_imp (isCNF_boundIn _) (allBoundIn_imp (addO_boundIn _ _ _) (isCNF_boundIn _)))) ha hb hc
  simp only [Form.subst,
    isCNF_subst (x := 0) (Or.inl (by omega)), isCNF_subst (x := 1) (Or.inl (by omega)), isCNF_subst (x := 2) (Or.inl (by omega)),
    isCNF_subst (x := 906) (Or.inr (by omega)), isCNF_subst (x := 907) (Or.inr (by omega)), isCNF_subst (x := 908) (Or.inr (by omega)),
    addO_subst (x := 0) (Or.inl (by omega)), addO_subst (x := 1) (Or.inl (by omega)), addO_subst (x := 2) (Or.inl (by omega)),
    addO_subst (x := 906) (Or.inr (by omega)), addO_subst (x := 907) (Or.inr (by omega)), addO_subst (x := 908) (Or.inr (by omega)),
    Term.subst, ↓reduceIte,
    show (1 : Nat) ≠ 0 by omega, show (2 : Nat) ≠ 0 by omega, show (2 : Nat) ≠ 1 by omega,
    show (906 : Nat) ≠ 1 by omega, show (906 : Nat) ≠ 2 by omega, show (907 : Nat) ≠ 2 by omega,
    show (907 : Nat) ≠ 906 by omega, show (908 : Nat) ≠ 906 by omega, show (908 : Nat) ≠ 907 by omega,
    term_subst_of_not_free a 907 _ (termBelow_not_mem ha (by omega)),
    term_subst_of_not_free a 908 _ (termBelow_not_mem ha (by omega)),
    term_subst_of_not_free b 908 _ (termBelow_not_mem hb (by omega))] at hi
  exact impE (impE (impE hi h1) h2) hadd

end PAKit.CNF

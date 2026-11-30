import PALogic.Spec
import L2Logic.Spec

/-!
# Parametric Buchholz Tree Ordinals (`OT`), `HydraRule` Data Typeclass, & TM Simulation Contract

Defines the rule-independent Buchholz (1987) labeled-tree / ordinal term syntax `OT`,
the Mathlib-style data typeclass `HydraRule`, the parametric coinitiality domains and
operational Hydra transition `hydraStep [HydraRule]`, and the abstract physical Turing
machine simulation interface `SimulatesBuchholzHydra [HydraRule]`:

1. Rule-independent syntax & structural operations:
   - Labels `Label`: `.fin (h : Nat)` or `.omega` (`Ω`).
   - Principal terms `PTerm.D v body` and ordered sums `OT := List PTerm`.
   - Subsystems `InT`, `InT0`, canonical seeds `towerOmega`, `seed`, `oneOT`, `twoOT`,
     `hasOmegaP`, `hasOmegaOT`, `Dom`, `dropLast`, `subTypedP`, `subTypedOT`,
     `stepOmegaP`, `stepOmegaOT`.
2. Data typeclass `HydraRule`:
   - `captureFin : Nat → Nat → Bool` (whether outer `.fin v0` captures inner `.typed u`)
   - `bareKeepOne : Bool` (whether bare `b[0] = []` uses `D_u(b[1])` instead of `D_u([])`)
3. Parametric operations `[HydraRule]`:
   - `pDom`, `otDom`, `stepConstP`, `stepConstOT`, `hydraStep`, `SimulatesBuchholzHydra`.
-/
set_option autoImplicit false

namespace BuchholzOrdinals

open PALogic.Spec

/-! ## 1. Buchholz Labels, Principal Terms, and Ordered Sums (`OT`) -/

inductive Label where
  | fin   : Nat → Label
  | omega : Label
  deriving DecidableEq, Repr

def Label.leLabel : Label → Label → Bool
  | .fin a, .fin b => decide (a ≤ b)
  | .fin _, .omega => true
  | .omega, .fin _ => false
  | .omega, .omega => true

inductive PTerm where
  | D : Label → List PTerm → PTerm
  deriving Repr

abbrev OT := List PTerm

mutual
def ptermEq : PTerm → PTerm → Bool
  | .D v1 b1, .D v2 b2 => (v1 == v2) && otEq b1 b2

def otEq : List PTerm → List PTerm → Bool
  | [], [] => true
  | x :: xs, y :: ys => ptermEq x y && otEq xs ys
  | _, _ => false
end

mutual
theorem ptermEq_iff : (p q : PTerm) → (ptermEq p q = true ↔ p = q)
  | .D v1 b1, .D v2 b2 => by
    simp only [ptermEq, Bool.and_eq_true, beq_iff_eq, otEq_iff b1 b2]
    exact ⟨fun ⟨hv, hb⟩ => by subst hv; subst hb; rfl,
           fun h => by injection h with hv hb; exact ⟨hv, hb⟩⟩

theorem otEq_iff : (xs ys : List PTerm) → (otEq xs ys = true ↔ xs = ys)
  | [], [] => by simp [otEq]
  | [], _ :: _ => by simp [otEq]
  | _ :: _, [] => by simp [otEq]
  | x :: xs, y :: ys => by
    simp only [otEq, Bool.and_eq_true, ptermEq_iff x y, otEq_iff xs ys]
    exact ⟨fun ⟨hx, hxs⟩ => by subst hx; subst hxs; rfl,
           fun h => by injection h with hx hxs; exact ⟨hx, hxs⟩⟩
end

instance : DecidableEq PTerm := fun p q =>
  if h : ptermEq p q = true then isTrue ((ptermEq_iff p q).mp h)
  else isFalse (fun heq => h ((ptermEq_iff p q).mpr heq))

/-- `InTP v p`: outer principal label `w` of `p = D w _` satisfies `w ≤ v`. -/
def InTP (v : Label) : PTerm → Prop
  | .D w _ => v.leLabel w = false → False

/-- Direct propositional order `Label.le w v` (`w ≤ v`). -/
def Label.le : Label → Label → Prop
  | .fin a, .fin b => a ≤ b
  | .fin _, .omega => True
  | .omega, .fin _ => False
  | .omega, .omega => True

/-- `InT v a`: every outer principal summand `D w _` of `a` satisfies `w ≤ v`
    (with arbitrary bodies, matching Buchholz 1987 `T_v`). -/
def InT (v : Label) (a : OT) : Prop :=
  ∀ p ∈ a, match p with | .D w _ => Label.le w v

abbrev InT0 (a : OT) : Prop := InT (.fin 0) a

/-- Nested `Ω` tower `D_Ω^d(0)`. -/
def towerOmega : Nat → OT
  | 0     => []
  | d + 1 => [.D .omega (towerOmega d)]

/-- Canonical battle seed `A_d = D_0(D_Ω^d(0))`. -/
def seed (d : Nat) : OT :=
  [.D (.fin 0) (towerOmega d)]

/-- Unit term `1 = [D (.fin 0) []]`. -/
def oneOT : OT := [.D (.fin 0) []]

/-- Two-unit term `2 = 1 + 1`. -/
def twoOT : OT := [.D (.fin 0) [], .D (.fin 0) []]

/- Predicate `HasOmega`: at least one node in the term carries label `.omega`. -/
mutual
def hasOmegaP : PTerm → Bool
  | .D .omega _ => true
  | .D (.fin _) b => hasOmegaOT b

def hasOmegaOT : List PTerm → Bool
  | [] => false
  | x :: xs => hasOmegaP x || hasOmegaOT xs
end

/-! ## 2. Rule-Independent Domains and Rightmost Substitution Operations -/

inductive Dom where
  | zero  : Dom
  | one   : Dom
  | fan2  : Dom
  | omega : Dom
  | typed : Nat → Dom
  deriving DecidableEq, Repr

/-- Drop the last element of a list. -/
def dropLast {α : Type} : List α → List α
  | [] => []
  | [_] => []
  | x :: y :: ys => x :: dropLast (y :: ys)

/- Substitute `z : OT` for the rightmost uncaught typed leaf (`Dom.typed u`). -/
mutual
def subTypedP (z : OT) : PTerm → List PTerm
  | .D _ [] => z
  | .D v (x :: xs) => [.D v (subTypedOT z (x :: xs))]

def subTypedOT (z : OT) : List PTerm → List PTerm
  | [] => []
  | [x] => subTypedP z x
  | x :: y :: ys => x :: subTypedOT z (y :: ys)
end

/- Replace the rightmost `Ω`-leaf (`Dom.omega`) by `D (.fin k) []`. -/
mutual
def stepOmegaP (k : Nat) : PTerm → List PTerm
  | .D _ [] => [.D (.fin k) []]
  | .D v (x :: xs) => [.D v (stepOmegaOT k (x :: xs))]

def stepOmegaOT (k : Nat) : List PTerm → List PTerm
  | [] => []
  | [x] => stepOmegaP k x
  | x :: y :: ys => x :: stepOmegaOT k (y :: ys)
end

/-! ## 3. Parametric `HydraRule` Data Typeclass & Operational Hydra Dynamics -/

/-- Pure operational rule parameters (Mathlib-style Data typeclass):
    - `captureFin v0 u`: whether finite label `.fin v0` captures domain `.typed u`.
    - `bareKeepOne`: whether bare typed capture (`b[0] = []`) substitutes `D_u(b[1])`
      instead of `D_u([])`. -/
class HydraRule where
  captureFin  : Nat → Nat → Bool
  bareKeepOne : Bool

mutual
def pDom [HydraRule] : PTerm → Dom
  | .D v [] =>
    match v with
    | .fin 0 => .one
    | .fin (u + 1) => .typed u
    | .omega => .omega
  | .D v (x :: xs) =>
    match otDom (x :: xs) with
    | .zero => .zero
    | .one => .fan2
    | .fan2 => .fan2
    | .omega => .omega
    | .typed u =>
      match v with
      | .fin v0 => if HydraRule.captureFin v0 u then .fan2 else .typed u
      | .omega => .typed u

def otDom [HydraRule] : List PTerm → Dom
  | [] => .zero
  | [x] => pDom x
  | _ :: y :: ys => otDom (y :: ys)
end

/- Deterministic age-preserving reduction step for `Dom.one` and `Dom.fan2`
   parameterized by `[HydraRule]`. -/
mutual
def stepConstP [HydraRule] : PTerm → List PTerm
  | .D _ [] => []
  | .D v (x :: xs) =>
    match otDom (x :: xs) with
    | .one =>
      let b0 := dropLast (x :: xs)
      [.D v b0, .D v b0]
    | .fan2 =>
      [.D v (stepConstOT (x :: xs))]
    | .typed u =>
      let b0 := subTypedOT [] (x :: xs)
      let z : OT :=
        if HydraRule.bareKeepOne && b0.isEmpty then [.D (.fin u) (subTypedOT oneOT (x :: xs))]
        else [.D (.fin u) b0]
      [.D v (subTypedOT z (x :: xs))]
    | _ => [.D v (x :: xs)]

def stepConstOT [HydraRule] : List PTerm → List PTerm
  | [] => []
  | [x] =>
    match pDom x with
    | .one => []
    | _ => stepConstP x
  | x :: y :: ys => x :: stepConstOT (y :: ys)
end

/-- Exact operational Hydra transition on `(a, p)` (`a : OT`, `p : Nat` stored stock tags):
    returns `none` when `a = []` (ready for renewal); otherwise returns `some (a', p', isOm)`
    where `a'` is the next tree, `p' = p + 2` on an `Ω` step (`a[p/2]`), and `p' = p` otherwise. -/
def hydraStep [HydraRule] (a : OT) (p : Nat) : Option (OT × Nat × Bool) :=
  match otDom a with
  | .zero => none
  | .omega => some (stepOmegaOT (p / 2) a, p + 2, true)
  | .one | .fan2 => some (stepConstOT a, p, false)
  | .typed _ => none

/-! ## 4. Abstract Physical TM Simulation Contract (`SimulatesBuchholzHydra`) -/

/-- `SimulatesBuchholzHydra M qMark symMark` witnesses that the blank-start binary Turing
    machine `M` with single marked transition `(qMark, symMark)` faithfully executes the
    recurrent Buchholz Hydra rounds `A_1, A_{p_0 + 1}, A_{p_1 + 1}, ...` under `[HydraRule]`:
    - `boot`: before mounting `(seed 1, 0)` at `tBootMount`, `M` fires `(qMark, symMark)`
      at a unique step `tBootMark < tBootMount`.
    - `work`: from any checkpoint `AtState t a p` with `InT0 a` and `hydraStep a p = some (a', p', _)`,
      `M` advances in `≥ 1` mark-free physical steps to `AtState t' a' p'` (`t < t'`).
    - `renew`: from any empty-contour checkpoint `AtState t [] p`, `M` fires `(qMark, symMark)`
      at a unique step `tMark ∈ [t, tNext)` and mounts `AtState tNext (seed (p + 1)) 0`. -/
structure SimulatesBuchholzHydra [HydraRule]
    (M : PALogic.Spec.Machine) (qMark : Nat) (symMark : Bool) where
  AtState : Nat → OT → Nat → Prop
  tBootMark : Nat
  tBootMount : Nat
  hBootOrder : tBootMark < tBootMount
  hBootBeep : PALogic.Spec.MarkedBeepAt M qMark symMark tBootMark
  hBootQuiet : ∀ t : Nat, t < tBootMount → t ≠ tBootMark →
    ¬ PALogic.Spec.MarkedBeepAt M qMark symMark t
  hBootMount : AtState tBootMount (seed 1) 0
  hWork : ∀ {t : Nat} {a a' : OT} {p p' : Nat} {isOm : Bool},
    AtState t a p → InT0 a → hydraStep a p = some (a', p', isOm) →
    ∃ t' : Nat, t < t' ∧
      (∀ s : Nat, t ≤ s → s < t' → ¬ PALogic.Spec.MarkedBeepAt M qMark symMark s) ∧
      AtState t' a' p'
  hRenew : ∀ {t p : Nat},
    AtState t [] p →
    ∃ tMark tNext : Nat, t ≤ tMark ∧ tMark < tNext ∧
      PALogic.Spec.MarkedBeepAt M qMark symMark tMark ∧
      (∀ s : Nat, t ≤ s → s < tNext → s ≠ tMark →
        ¬ PALogic.Spec.MarkedBeepAt M qMark symMark s) ∧
      AtState tNext (seed (p + 1)) 0

end BuchholzOrdinals

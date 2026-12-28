import GradedClocks.Internal.ApertureTierNeeds
import GradedClocks.Internal.ApertureTierEnter

/-! Executable interpretation of all numerical source terms on actual
physical slots. Addition and multiplication use only numerical iteration.
Entering a numeric source binder increments the addresses of all surviving
methods uniformly, irrespective of their own grades. -/
namespace Aperture.Tier.Source
open Z3Source Pure.Oracle Descent
open Aperture.Pure (extend)
open Tame (Check)
local infixr:67 " +: " => Frame.push

variable {c : Ctx} {v : Assignment} {g : Stream} {R : PRel} {ρ : Pure.Oracle.Env}
  {Δ : Frame c}

def Frame.pushNum (h : c.allows .nat = true) (Δ : Frame c) : Frame (c.push .nat) where
  types := N :: Δ.types
  nums := extend 0 (fun i => Δ.nums i + 1)
  st t i := Δ.st t i + 1
  gd t i := Δ.gd t i + 1
  numeric i hi := by
    rw [deeper h,ite_eq_left rfl] at hi
    cases i with
    | zero => rfl
    | succ i => exact Δ.numeric i (Nat.lt_of_succ_lt_succ hi)
  fields t i hi := by
    rw [deeper h,ite_eq_right (by intro e; cases e)] at hi
    exact Δ.fields t i hi

theorem pushNumReady (h : c.allows .nat = true) (ok : Ready v g R Δ ρ) (i : Nat) :
    Ready (v.num i) g R (Δ.pushNum h) (extend (.num i) ρ) := by
  constructor
  · intro n hn
    rw [deeper h,ite_eq_left rfl] at hn
    cases n with
    | zero => rfl
    | succ n => exact ok.1 n (Nat.lt_of_succ_lt_succ hn)
  · intro t n hn
    rw [deeper h,ite_eq_right (by intro e; cases e)] at hn
    exact ok.2 t n hn

namespace Num

def step : E := .lam (.succ 0)
def plus (i j : Nat) : E := .bind (.lam step) (.recN (i+1) 0 (j+1))
def times : E := .bind .zero (.bind (.lam (.lam (plus 0 4))) (.recN 1 0 2))

variable {i j l x y : Nat} {Γ : List Ty}

def plusTyped (hx : Γ[i]? = some N) (hy : Γ[j]? = some N) :
    Check l Γ (plus i j) N :=
  .bind (.lam (.lam (.succ rfl))) (.recN hx rfl hy)

def timesTyped (Γ) : Check l (N :: N :: Γ) times N :=
  .bind .zero (.bind (.lam (.lam (plusTyped rfl rfl))) (.recN rfl rfl rfl))

theorem steps (g : Stream) (ρ : Pure.Oracle.Env) (x y : Nat) :
    Run g (.iter (.num x) (.clos step ρ) y) (.num (x+y)) := by
  induction y with
  | zero => exact .base
  | succ i ih => exact .step ih (.advance (.beta .lam) (.beta (.succ rfl)))

theorem plusRun (hx : ρ i = .num x) (hy : ρ j = .num y) :
    Run g (.run (plus i j) ρ) (.num (x+y)) := by
  refine .bind .lam (.recN hy ?_)
  change Run g (.iter (ρ i) (.clos step ρ) y) _
  rw [hx]
  exact steps _ _ _ _

theorem timesRun (g : Stream) (ρ : Pure.Oracle.Env) (x y : Nat) :
    Run g (.run times (extend (.num y) (extend (.num x) ρ))) (.num (x*y)) := by
  refine .bind .zero (.bind .lam (.recN (n := y) rfl ?_))
  let σ := extend (.num 0) (extend (.num y) (extend (.num x) ρ))
  suffices h : ∀ n, Run g (.iter (.num 0) (.clos (.lam (plus 0 4)) σ) n) (.num (x*n)) from h y
  intro n
  induction n with
  | zero => exact .base
  | succ i ih =>
    exact .step ih (.advance (.beta .lam) (.beta (plusRun (x := x*i) (y := x) rfl rfl)))

end Num

def number : NumTm → Frame c → E
  | .zero, _ => .zero
  | .var i, Δ => .ret (Δ.nums i)
  | .succ t, Δ => .bind (number t Δ) (.succ 0)
  | .add t u, Δ => .bind (number t Δ) (.bind (number u (N +: Δ)) (Num.plus 1 0))
  | .mul t u, Δ => .bind (number t Δ) (.bind (number u (N +: Δ)) Num.times)

def numberTyped : (t : NumTm) → (Δ : Frame c) → t.wf c = true →
    Check (grade c) Δ.types (number t Δ) N
  | .zero, _, _ => .zero
  | .var i, Δ, h => .ret (Δ.numeric i (of_decide_eq_true ((Bool.and_eq_true _ _).mp h).2))
  | .succ t, Δ, h => .bind (numberTyped t Δ h) (.succ rfl)
  | .add a b, Δ, h =>
    .bind (numberTyped a Δ ((Bool.and_eq_true _ _).mp h).1)
      (.bind (numberTyped b (N +: Δ) ((Bool.and_eq_true _ _).mp h).2) (Num.plusTyped rfl rfl))
  | .mul a b, Δ, h =>
    .bind (numberTyped a Δ ((Bool.and_eq_true _ _).mp h).1)
      (.bind (numberTyped b (N +: Δ) ((Bool.and_eq_true _ _).mp h).2) (Num.timesTyped _))

theorem numberRun (t : NumTm) (Δ : Frame c) (h : t.wf c = true) (ok : Ready v g R Δ ρ) :
    Run g (.run (number t Δ) ρ) (.num (num v.nums t)) := by
  induction t generalizing Δ ρ with
  | zero => exact .zero
  | var i =>
    rw [num,← ok.1 i (of_decide_eq_true ((Bool.and_eq_true _ _).mp h).2)]
    exact .ret
  | succ t ih => exact .bind (ih Δ h ok) (.succ (n := num v.nums t) rfl)
  | add a b ia ib =>
    obtain ⟨ha,hb⟩ := (Bool.and_eq_true _ _).mp h
    exact .bind (ia Δ ha ok) (.bind (ib (N +: Δ) hb (pushReady ok _ _))
      (Num.plusRun (x := num v.nums a) (y := num v.nums b) rfl rfl))
  | mul a b ia ib =>
    obtain ⟨ha,hb⟩ := (Bool.and_eq_true _ _).mp h
    exact .bind (ia Δ ha ok) (.bind (ib (N +: Δ) hb (pushReady ok _ _))
      (Num.timesRun _ _ _ _))

end Aperture.Tier.Source

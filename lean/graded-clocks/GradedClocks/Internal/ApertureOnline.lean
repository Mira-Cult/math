import GradedClocks.Internal.ApertureTypedSeed
import GradedClocks.Internal.ApertureReader

/-! Online state translation, oracle implementation. A computation returns
through a continuation; an invalid extension returns immediately. -/
namespace Aperture.Pure.Online
open Syntax (Proper)
open Cache
abbrev Pred := Value → Prop
abbrev Obs := Tree Nat

def Returns (c : Stack → Config) (P : Pred) :=
  ∀ k t, (∀ v, P v → Runs (.ret v k) t) → Runs (c k) t

def Yields (m : S) (ρ : Locals) := Returns (.eval m ρ ·)
def Calls (f x : Value) := Returns (.call f x ·)
def Arrow (P Q : Pred) (f : Value) := ∀ x, P x → Calls f x Q

theorem app {m a ρ P Q} (f : Yields m ρ (Arrow P Q)) (x : Yields a ρ P) :
    Yields (.app m a) ρ Q := by
  intro k t h
  apply Runs.app
  apply f
  intro v hv
  apply Runs.arg
  apply x
  intro u hu
  exact .fn (hv u hu k t h)

theorem var {ρ : Locals} {i : Nat} {P : Pred} (h : P (ρ i)) :
    Yields (.var i) ρ P := fun _ _ cont => .var (cont _ h)

theorem lam {m ρ} {P : Pred} (h : P (Value.clos m ρ)) :
    Yields (.lam m) ρ P := fun _ _ cont => .lam (cont _ h)

-- Church iteration can carry an arbitrary invariant indexed by the count.
def Num (n : Nat) (v : Value) :=
  ∀ (P : Nat → Pred) f, (∀ j, Arrow (P j) (P (j+1)) f) → Calls v f (Arrow (P 0) (P n))

theorem numeral (n : Nat) : Num n (.num n) := by
  intro P f step k t h
  apply Runs.num
  apply h
  intro x hx l u finish
  apply Runs.iter
  suffices loop : ∀ i j v, P j v → (∀ y, P (j+i) y → Runs (.ret y l) u) →
      Runs (.ret v (.more i f l)) u from loop n 0 x hx (by simpa using finish)
  intro i
  induction i with
  | zero => exact fun j v hv post => .endIter (post v hv)
  | succ i ih =>
    intro j v hv post
    apply Runs.stepIter
    apply step j v hv
    intro y hy
    exact ih (j+1) y hy (by rw [show j+1+i = j+(i+1) by omega]; exact post)

-- The terminal value is ignored. Use the identity at N.
def I := Proper.arr N N
def Next := Proper.arr N I
def Fill := Proper.arr N (.arr Next I)
def Reply := Proper.arr N Next
def Comp := Proper.arr N (.arr Reply I)
def Read := Proper.arr N Comp

structure Closed (a : Proper) (P : Pred) where
  term : S
  typed : ∀ Γ, CBV Γ term a
  sound : ∀ ρ, Yields term ρ P

abbrev State := List Nat → Pred
abbrev Test := Nat → Nat → Nat

abbrev ok (e : Test) (p : List Nat) (y : Nat) :=
  p.length = 0 ∨ e y (lookup p (p.length-1)) = 1

-- Checked extension is a pure test and a suspended success branch.
def Pushes (e : Test) (st : State) (f : Value) :=
  ∀ p σ, st p σ → Calls f σ (fun g => ∀ y v, Num y v →
    Calls g v (fun b => ∀ k t,
      (ok e p y → ∀ τ, st (p ++ [y]) τ → Runs (.call k τ .done) t) →
      (¬ ok e p y → t = .leaf) → Runs (.call b k .done) t))

def Binary (st : State) (fn : Nat → List Nat → Nat) (f : Value) :=
  ∀ i v, Num i v → Calls f v (fun g => ∀ p σ, st p σ → Calls g σ (Num (fn i p)))

structure Library (e : Test) where
  st : State
  empty : Closed N (st [])
  succ : Closed (.arr N N) (fun f => ∀ i, Arrow (Num i) (Num (i+1)) f)
  missing : Closed (.arr N (.arr N N)) (Binary st (fun i p => i+1-p.length))
  fetch : Closed (.arr N (.arr N N)) (Binary st (fun i p => lookup p i))
  push : Closed (.arr N (.arr N (.arr Next I))) (Pushes e st)

-- λprev σ k. push σ draw (λτ. prev τ k)
def step (push : S) : S := .lam (.lam (.lam
  (.app (.app (.app push (.var 1)) .draw)
    (.lam (.app (.app (.var 3) (.var 0)) (.var 1))))))
def base : S := .lam (.lam (.app (.var 0) (.var 1)))

def Fills (e : Test) (st : State) (n : Nat) (f : Value) :=
  ∀ p σ, st p σ → Calls f σ (fun g => ∀ k (u : List Nat → Obs),
    (∀ q τ, st q τ → Runs (.call k τ .done) (u q)) →
    Runs (.call g k .done) (fill e n p u))

variable {e : Test} (L : Library e)

theorem baseOK (ρ : Locals) : Yields base ρ (Fills e L.st 0) := by
  apply lam
  intro p σ hσ k t h
  apply Runs.beta
  apply Runs.lam
  apply h
  intro a u ha
  exact .beta (.app (.var (.arg (.var (.fn (ha p σ hσ))))))

theorem stepOK (ρ : Locals) : Yields (step L.push.term) ρ
    (fun f => ∀ j, Arrow (Fills e L.st j) (Fills e L.st (j+1)) f) := by
  apply lam
  intro j prev ih k t h
  apply Runs.beta
  apply Runs.lam
  apply h
  intro p σ hσ k' t' h'
  apply Runs.beta
  apply Runs.lam
  apply h'
  intro a u ha
  apply Runs.beta
  apply Runs.app
  apply Runs.app
  apply Runs.app
  apply L.push.sound
  intro f hf
  apply Runs.arg
  apply Runs.var
  apply Runs.fn
  apply hf p σ hσ
  intro g hg
  apply Runs.arg
  rw [fill]
  apply Runs.draw
  intro y
  apply Runs.fn
  apply hg y _ (numeral y)
  intro b hb
  apply Runs.arg
  apply Runs.lam
  apply Runs.fn
  apply hb
  · intro valid τ hτ
    unfold ok at valid; rw [ite_eq_left valid]
    apply Runs.beta
    apply Runs.app
    apply Runs.app
    apply Runs.var
    apply Runs.arg
    apply Runs.var
    apply Runs.fn
    apply ih _ τ hτ
    intro g' hg'
    exact .arg (.var (.fn (hg' a u ha)))
  · intro bad
    unfold ok at bad; rw [ite_eq_right bad]

end Aperture.Pure.Online

import GradedClocks.Internal.ApertureBinary
import GradedClocks.Internal.ApertureCachePR

namespace Aperture.Pure.Online
open Bridge Cache Syntax
def store (p : List Nat) := Num (saved p)

-- The bit iterates at a thunk type. The failing case never invokes k.
def Thunk := Proper.arr I I
def idN : S := .lam (.var 0)
def proceed : S := .lam (.lam (.app (.var 2)
  (.app (.app (binary snoc) (.var 4)) (.var 3))))
def push (e : PR 2) : S := .lam (.lam (.lam
  (.app (.app (.app (.app (.app (binary (validBit e)) (.var 2)) (.var 1))
    proceed) (.lam idN)) idN)))

def proceedTyped (Γ : List Proper) : CBV (Next::N::N::Γ) proceed (.arr Thunk Thunk) :=
  .lam (.lam (.app (a := N) (.var rfl) (.app (a := N)
    (.app (a := N) (binaryTyped snoc _) (.var rfl)) (.var rfl))))

def pushTyped (e : PR 2) (Γ : List Proper) : CBV Γ (push e) (.arr N (.arr N (.arr Next I))) :=
  .lam (.lam (.lam (.app (a := I) (.app (a := Thunk)
    (.app (a := .arr Thunk Thunk)
      (atType Thunk (.app (a := N) (.app (a := N) (binaryTyped (validBit e) _) (.var rfl)) (.var rfl)))
      (proceedTyped Γ)) (.lam (.lam (.var rfl)))) (.lam (.var rfl)))))

def Choice (p : List Nat) (y : Nat) (k : Value) (n : Nat) (c : Value) :=
  ∀ u t, (n ≠ 0 → ∀ τ, store (p ++ [y]) τ → Runs (.call k τ .done) t) →
    (n = 0 → t = .leaf) → Runs (.call c u .done) t

theorem proceedOK {ρ : Locals} {p y} (hp : store p (ρ 2)) (hy : Num y (ρ 1)) :
    Yields proceed ρ (fun f => ∀ j, Arrow (Choice p y (ρ 0) j) (Choice p y (ρ 0) (j+1)) f) := by
  apply lam
  intro j prev _ k t post
  apply Runs.beta
  apply Runs.lam
  apply post
  intro u obs yes _
  apply Runs.beta
  apply Runs.app
  apply Runs.var
  apply Runs.arg
  apply app (app (binaryOKPR snoc (extend u (extend prev ρ)) (saved p) y) (var (i := 4) hp)) (var (i := 3) hy)
  intro τ hτ
  rw [snocOK] at hτ
  exact .fn (yes (Nat.succ_ne_zero _) τ hτ)

theorem pushOK (e : PR 2) (ρ : Locals) : Yields (push e) ρ (Pushes (test e) store) := by
  apply lam
  intro p σ hp k t post
  apply Runs.beta
  apply Runs.lam
  apply post
  intro y v hy l u cont
  apply Runs.beta
  apply Runs.lam
  apply cont
  intro a obs yes no
  apply Runs.beta
  apply Runs.app
  apply Runs.app
  apply Runs.app
  apply app (app (binaryOKPR (validBit e) (extend a (extend v (extend σ ρ))) (saved p) y)
    (var (i := 2) hp)) (var (i := 1) hy)
  intro bit hb
  apply Runs.arg
  apply proceedOK (p := p) (y := y) hp hy
  intro f hf
  apply Runs.fn
  apply hb (Choice p y a) f hf
  intro g hg
  apply Runs.arg
  apply Runs.lam
  apply Runs.fn
  apply hg
  · intro x o _ bad
    rw [bad rfl]
    exact .beta (.lam .done)
  intro b h
  apply Runs.arg
  apply Runs.lam
  apply Runs.fn
  apply h
  · intro pos; apply yes; rw [validOK] at pos; split at pos <;> simp_all
  · intro neg; apply no; rw [validOK] at neg; split at neg <;> simp_all

def fromBinary (p : PR 2) (fn : Nat → List Nat → Nat)
    (h : ∀ q i, test p i (saved q) = fn i q) : Closed Select (Binary store fn) where
  term := binary p
  typed := binaryTyped p
  sound ρ := by
    apply lam
    intro i x hx k t post
    apply Runs.beta
    apply Runs.lam
    apply post
    intro q y hy l u cont
    apply Runs.beta
    rw [← h q i] at cont
    exact emitGood p (twoGood ρ hx hy) 0 _ (fun _ => rfl) _ _ cont

def library (e : PR 2) : Library (test e) where
  st := store
  empty := ⟨zero,zeroTyped,zeroOK⟩
  succ := ⟨succ,succTyped,succOK⟩
  missing := fromBinary deficit _ deficitOK
  fetch := fromBinary fetch _ fetchOK
  push := ⟨push e,pushTyped e,pushOK e⟩

end Aperture.Pure.Online

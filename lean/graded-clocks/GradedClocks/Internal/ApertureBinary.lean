import GradedClocks.Internal.ApertureChurchPR

namespace Aperture.Pure.Online
open Syntax (Proper)
open Bridge

def twoArgs : Fin 2 → Frag :=
  Fin.cases (fun d => .var (1+d)) (fun _ d => .var d)

def binary (p : PR 2) : S := .lam (.lam (emit p twoArgs 0))

def twoTyped (Γ : List Proper) (i : Fin 2) : Typed (N::N::Γ) (twoArgs i) := by
  refine Fin.cases ?_ (fun _ => ?_) i
  · intro Δ
    change CBV _ (.var (1+Δ.length)) _
    exact .var (by rw [Nat.add_comm]; simp)
  · intro Δ
    change CBV _ (.var Δ.length) _
    exact .var (by simp)

def binaryTyped (p : PR 2) (Γ : List Proper) : CBV Γ (binary p) Select :=
  .lam (.lam (emitTyped p (twoTyped Γ) []))

theorem twoGood {a b x y} (ρ : Locals) (hx : Num a x) (hy : Num b y) (i : Fin 2) :
    Good (extend y (extend x ρ)) (twoArgs i) (cons a (cons b Fin.elim0) i) := by
  refine Fin.cases ?_ (fun j => ?_) i
  · intro d σ hs
    exact var (i := 1+d) (P := Num a) (by rw [hs]; exact hx)
  refine Fin.cases ?_ (fun i => Fin.elim0 i) j
  intro d σ hs
  have eq : σ d = y := by simpa [extend] using hs 0
  exact var (i := d) (P := Num b) (by rw [eq]; exact hy)

theorem binaryOKPR (p : PR 2) (ρ : Locals) (a b : Nat) :
    Yields (binary p) ρ (Arrow (Num a) (Arrow (Num b) (Num (test p a b)))) := by
  apply lam
  intro x hx k t post
  apply Runs.beta
  apply Runs.lam
  apply post
  intro y hy l u cont
  apply Runs.beta
  exact emitGood p (twoGood ρ hx hy) 0 _ (fun _ => rfl) _ _ cont

end Aperture.Pure.Online

import GradedClocks.Internal.ApertureChurch

namespace Aperture.Pure.Online
open Syntax (Proper)
open Bridge

-- A fragment is parameterized by the number of extra surrounding binders.
-- Composition substitutes only pure numerical computations.
abbrev Frag := Nat → S
def proj (s : Bool) : Frag := fun d => .app (.var d) (get s)
def under (t : Frag) : Frag := fun d => t (d+1)
def argsStep {n} (x : Fin n → Frag) : Fin (n+2) → Frag :=
  Fin.cases (proj false) (Fin.cases (proj true) (under ∘ x))

def loopTerm (count init next : S) : S :=
  .app (.app (.app count
    (.lam (.app (.app mk next) (.app succ (proj true 0)))))
    (.app (.app mk init) zero)) (get false)

def emit {n} : PR n → (Fin n → Frag) → Frag
  | .zero, _ => fun _ => zero
  | .succ, x => fun d => .app succ (x 0 d)
  | .proj i, x => x i
  | .comp f g, x => emit f (fun i => emit (g i) x)
  | .recN b h, x => fun d =>
    let rest := fun i => x (Fin.succ i)
    loopTerm (x 0 d) (emit b rest d)
      (emit h (argsStep (fun i k => rest i (k+d))) 0)

def Typed (Γ : List Proper) (x : Frag) := ∀ Δ : List Proper, CBV (Δ ++ Γ) (x Δ.length) N

def projTyped (Γ : List Proper) (s : Bool) : Typed (Pair::Γ) (proj s) := by
  intro Δ
  exact .app (a := Select) (.var (by simp [Pair])) (getTyped _ s)

def stepTypedPR {Γ n} {x : Fin n → Frag} (h : ∀ i, Typed Γ (x i))
    (Δ : List Proper) (i : Fin (n+2)) :
    Typed (Pair :: (Δ ++ Γ)) (argsStep (fun i k => x i (k+Δ.length)) i) := by
  refine Fin.cases (projTyped _ false) (fun j => ?_) i
  refine Fin.cases (projTyped _ true) (fun k => ?_) j
  intro Θ
  have g := h k (Θ ++ Pair :: Δ)
  simp only [List.append_assoc,List.cons_append,List.length_append,List.length_cons] at g
  rw [show Θ.length + (Δ.length + 1) = Θ.length + 1 + Δ.length by omega] at g
  exact g

def loopTyped {Γ m a b} (c : CBV Γ m N) (z : CBV Γ a N) (s : CBV (Pair::Γ) b N) :
    CBV Γ (loopTerm m a b) N :=
  .app (a := Select) (.app (a := Pair)
    (.app (a := .arr Pair Pair) (atType Pair c)
      (.lam (.app (a := N) (.app (a := N) (mkTyped _) s)
        (.app (a := N) (succTyped _) (projTyped Γ true [])))))
    (.app (a := N) (.app (a := N) (mkTyped _) z) (zeroTyped _))) (getTyped _ false)

def emitTyped {Γ n} (p : PR n) {x : Fin n → Frag} (h : ∀ i, Typed Γ (x i)) :
    Typed Γ (emit p x) := by
  match n, p with
  | _, .zero => exact fun _ => zeroTyped _
  | _, .succ => exact fun Δ => .app (a := N) (succTyped _) (h 0 Δ)
  | _, .proj i => exact h i
  | _, .comp f g => exact emitTyped f (x := fun i => emit (g i) x) (fun i => emitTyped (g i) h)
  | _, .recN b g =>
    intro Δ
    let rest := fun i => x (Fin.succ i)
    have hr : ∀ i, Typed Γ (rest i) := fun i => h i.succ
    exact loopTyped (h 0 Δ) (emitTyped b hr Δ) (emitTyped g (stepTypedPR hr Δ) [])

def Good (ρ : Locals) (x : Frag) (i : Nat) :=
  ∀ d (σ : Locals), (∀ j, σ (j+d) = ρ j) → Yields (x d) σ (Num i)

theorem nextGood {ρ σ : Locals} {d n a b} {v} {x : Fin n → Frag} {y : Fin n → Nat}
    (h : ∀ i, Good ρ (x i) (y i)) (hs : ∀ j, σ (j+d) = ρ j) (hv : Both a b v)
    (i : Fin (n+2)) :
    Good (extend v σ) (argsStep (fun i k => x i (k+d)) i) (cons a (cons b y) i) := by
  refine Fin.cases ?_ (fun j => ?_) i
  · intro l τ ht
    have eq : τ l = v := by simpa [extend] using ht 0
    exact getOK (a := a) (b := b) false (var (i := l) (by rw [eq]; exact hv))
  refine Fin.cases ?_ (fun k => ?_) j
  · intro l τ ht
    have eq : τ l = v := by simpa [extend] using ht 0
    exact getOK (a := a) (b := b) true (var (i := l) (by rw [eq]; exact hv))
  intro l τ ht
  apply h k (l+1+d) τ
  intro m
  rw [show m+(l+1+d) = (m+d+1)+l by omega,ht]
  exact hs m

theorem loopOK {ρ m z s n} (r : Nat → Nat)
    (count : Yields m ρ (Num n)) (init : Yields z ρ (Num (r 0)))
    (step : ∀ j v, Both (r j) j v → Yields s (extend v ρ) (Num (r (j+1)))) :
    Yields (loopTerm m z s) ρ (Num (r n)) := by
  let P := fun j => Both (r j) j
  have iter : Yields (.app m (.lam (.app (.app mk s) (.app succ (proj true 0))))) ρ
      (Arrow (P 0) (P n)) := by
    intro k t post
    apply Runs.app
    apply count
    intro v hv
    apply Runs.arg
    apply Runs.lam
    apply Runs.fn
    refine hv P _ ?_ k t post
    intro j x hx l u cont
    apply Runs.beta
    have first := app (mkOK (extend x ρ) (r (j+1)) (j+1)) (step j x hx)
    have next : Yields succ (extend x ρ) (Arrow (Num j) (Num (j+1))) :=
      fun _ _ c => succOK _ _ _ (fun f hf => c f (hf j))
    have cur : Yields (proj true 0) (extend x ρ) (Num j) :=
      getOK (a := r j) (b := j) true (var hx)
    exact app first (app next cur) l u cont
  have pair := app iter (app (app (mkOK ρ (r 0) 0) init) (zeroOK ρ))
  exact getOK false pair

theorem emitGood {n ρ} (p : PR n) {x : Fin n → Frag} {y : Fin n → Nat}
    (h : ∀ i, Good ρ (x i) (y i)) : Good ρ (emit p x) (p.eval y) := by
  induction p generalizing ρ with
  | zero => exact fun _ _ _ => zeroOK _
  | succ =>
    intro d σ hs
    have next : Yields succ σ (Arrow (Num (y 0)) (Num (y 0+1))) :=
      fun _ _ c => succOK _ _ _ (fun f hf => c f (hf _))
    exact app next (h 0 d σ hs)
  | proj i => exact h i
  | comp f g ih jh =>
    exact ih (x := fun i => emit (g i) x) (y := fun i => (g i).eval y) (fun i => jh i h)
  | recN b g ih jh =>
    intro d σ hs
    let ys := fun i => y (Fin.succ i)
    let r : Nat → Nat := Nat.rec (b.eval ys) (fun i a => g.eval (cons a (cons i ys)))
    have hr : ∀ i, Good ρ (x (Fin.succ i)) (ys i) := fun i => h i.succ
    apply loopOK r (h 0 d σ hs) (ih hr d σ hs)
    intro j v hv
    exact jh (nextGood hr hs hv) 0 _ (fun _ => rfl)

end Aperture.Pure.Online

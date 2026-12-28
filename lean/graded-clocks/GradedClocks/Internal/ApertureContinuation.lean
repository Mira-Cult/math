import GradedClocks.Internal.ApertureTyping

namespace Aperture.Pure
open Syntax (Proper)

variable {Γ Δ Θ : List Proper} {r s : Nat → Nat} {a b : Proper} {k t : T}

def Ren (Γ Δ : List Proper) (r : Nat → Nat) :=
  ∀ {i : Nat} {a}, Γ[i]? = some a → Δ[r i]? = some a

theorem Ren.lift (h : Ren Γ Δ r) : Ren (a::Γ) (a::Δ) (liftRen r) := by
  intro i b e
  cases i with
  | zero => exact e
  | succ j => exact h (i := j) e

theorem Ren.map (h : Ren Γ Δ r) (f : Proper → Proper) : Ren (Γ.map f) (Δ.map f) r := by
  intro i a e
  rw [List.getElem?_map] at e ⊢
  cases g : Γ[i]? with
  | none => simp [g] at e
  | some b => rw [h g]; rw [g] at e; exact e

def Deriv.rename {Γ Δ r t a} (d : Deriv Γ t a) (h : Ren Γ Δ r) : Deriv Δ (ren r t) a := by
  match d with
  | .var e => exact .var (h e)
  | .lam u => exact .lam (u.rename h.lift)
  | .app f x => exact .app (f.rename h) (x.rename h)
  | .z => exact .z
  | .q u => exact .q (u.rename h)
  | .gen u => exact .gen (u.rename (h.map _))
  | .spec x u => exact .spec x (u.rename h)

-- A continuation must accept a typed value in every renamed context.
def Accept (Γ : List Proper) (a : Proper) (k : T) :=
  ∀ {Δ} {r : Nat → Nat}, Ren Γ Δ r → ∀ {t}, Deriv Δ t a →
    Deriv Δ (plug (ren (liftRen r) k) t) .ground

theorem renVar (r : Nat → Nat) : ren r = sub (T.var ∘ r) := by
  funext u
  simpa only [subId] using (subRen T.var r u)

theorem renUp (r : Nat → Nat) : ren (liftRen r) = sub (up (T.var ∘ r)) := by
  rw [renVar]
  congr 1
  funext i; cases i <;> rfl

def Accept.rename (d : Accept Γ a k) (h : Ren Γ Δ r) :
    Accept Δ a (ren (liftRen r) k) := by
  intro Θ s hs v hv
  have e : liftRen s ∘ liftRen r = liftRen (s ∘ r) := by funext i; cases i <;> rfl
  rw [renComp,e]
  exact d (r := s ∘ r) (fun g => hs (h g)) hv

def Accept.run (d : Accept Γ a k) (v : Deriv Γ t a) : Deriv Γ (plug k t) .ground := by
  have e : T.var ∘ liftRen id = T.var := by funext i; cases i <;> rfl
  have g := d (r := id) (fun h => h) v
  rw [renVar,e,subId] at g
  exact g

def Accept.body (d : Accept Γ a k) : Deriv (a::Γ) k .ground := by
  have g := d (Δ := a::Γ) (r := Nat.succ) (fun h => h) (.var (i := 0) rfl)
  have e : extend (T.var 0) T.var ∘ liftRen Nat.succ = T.var := by funext i; cases i <;> rfl
  rw [plug,subRen,e,subId] at g
  exact g

def acceptCall (d : Deriv Γ t (.arr a .ground)) : Accept Γ a (callK t) := by
  intro Δ r h v hv
  rw [renUp,subCall,plugCall,← renVar]
  exact .app (d.rename h) hv

def acceptApply (g : Deriv Γ t (.arr a (C b))) (d : Accept Γ b k) : Accept Γ a (applyK t k) := by
  intro Δ r h v hv
  rw [renUp,subApply,plugApply,← renVar,← renUp]
  exact .app (.app (g.rename h) hv) (.lam (Accept.body (d.rename h)))

theorem renArg (r : Nat → Nat) (m ρ k) :
    ren (liftRen r) (argK m ρ k) = argK m (ren r ∘ ρ) (ren (liftRen r) k) := by
  rw [argK,argK,renUp,renVar,subCompile,subApply,subWeaken]
  have e : sub (up (T.var ∘ r)) ∘ (shift ∘ ρ) = shift ∘ (sub (T.var ∘ r) ∘ ρ) :=
    funext fun _ => subShift _ _
  rw [e]; rfl

end Aperture.Pure

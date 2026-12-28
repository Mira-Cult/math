import GradedClocks.Internal.ApertureSpecialize
import GradedClocks.Internal.ApertureCpsScope

/-! Curry-style judgments for the unpulsed translation. Open type indices
are parameters. Generalization shifts the entire ambient term context. -/
namespace Aperture.Pure
open Syntax (Proper Argument normalize specialized Judgment)

def C (a : Proper) := Proper.arr (.arr a .ground) .ground

def V : Proper → Proper
  | .ground => .ground
  | .var i => .var i
  | .app f v => .app f (V v)
  | .arr a b => .arr (V a) (C (V b))
  | .all op u => .all op (V u)

def VA : Argument → Argument
  | .proper u => .proper (V u)
  | .lambda u => .lambda (V u)
  | .bare f => .bare f

theorem vWeak (p o c d : Nat) (u : Proper) :
    V (Syntax.weaken p o c d u) = Syntax.weaken p o c d (V u) := by
  induction u generalizing c d with
  | all b u ih => cases b <;> simp [V,Syntax.weaken,ih]
  | _ => simp_all [V,C,Syntax.weaken]

theorem vInsert (x : Proper) (p o : Nat) (u : Proper) :
    V (Syntax.insert x p o u) = Syntax.insert (V x) p o (V u) := by
  induction u generalizing p o with
  | all b u ih => cases b <;> simp [V,Syntax.insert,ih]
  | var i => by_cases e : p = i <;> simp [V,Syntax.insert,e,vWeak]
  | _ => simp_all [V,C,Syntax.insert]

theorem vInst (x : Proper) (p o : Nat) (u : Proper) :
    V (Syntax.instantiate x p o u) = Syntax.instantiate (V x) p o (V u) := by
  induction u generalizing p o with
  | all b u ih => cases b <;> simp [V,Syntax.instantiate,ih]
  | app f v ih => by_cases e : o = f <;> simp [V,Syntax.instantiate,e,vWeak,vInsert,ih]
  | _ => simp_all [V,C,Syntax.instantiate]

theorem vNorm (x : Argument) (u : Proper) :
    V (normalize x u) = normalize (VA x) (V u) := by
  cases x with
  | proper a => exact vInsert a 0 0 u
  | lambda a => exact vInst a 0 0 u
  | bare f => exact vInst (.app f (.var 0)) 0 0 u

def N := Proper.all false (.arr (.arr (.var 0) (.var 0)) (.arr (.var 0) (.var 0)))

def bump (op : Bool) := Syntax.weaken (if op then 0 else 1) (if op then 1 else 0) 0 0

inductive Deriv : List Proper → T → Proper → Type where
  | var {Γ : List Proper} {i a} : Γ[i]? = some a → Deriv Γ (.var i) a
  | lam {Γ b a u} : Deriv (a::Γ) b u → Deriv Γ (.lam b) (.arr a u)
  | app {Γ f x a b} : Deriv Γ f (.arr a b) → Deriv Γ x a → Deriv Γ (.app f x) b
  | z {Γ} : Deriv Γ .z .ground
  | q {Γ k} : Deriv Γ k (.arr N .ground) → Deriv Γ (.q k) .ground
  | gen {Γ : List Proper} {op t a} : Deriv (Γ.map (bump op)) t a → Deriv Γ t (.all op a)
  | spec {Γ t a} (x : Argument) : Deriv Γ t (.all x.operator a) → Deriv Γ t (normalize x a)

def Deriv.rows {Γ t a} (d : Deriv Γ t a) : List Judgment :=
  match d with
  | .var _ | .z => [⟨Γ,a,none⟩]
  | .lam b => ⟨Γ,a,none⟩ :: b.rows
  | .app f x => ⟨Γ,a,none⟩ :: (f.rows ++ x.rows)
  | .q k => ⟨Γ,a,none⟩ :: k.rows
  | .gen b => ⟨Γ,a,none⟩ :: b.rows
  | @Deriv.spec _ _ u x h => specialized Γ u x :: h.rows

def ValueForm : S → Prop
  | .var _ | .lam _ => True
  | _ => False

inductive CBV : List Proper → S → Proper → Type where
  | var {Γ : List Proper} {i a} : Γ[i]? = some a → CBV Γ (.var i) a
  | lam {Γ b a u} : CBV (a::Γ) b u → CBV Γ (.lam b) (.arr a u)
  | app {Γ f x a b} : CBV Γ f (.arr a b) → CBV Γ x a → CBV Γ (.app f x) b
  | draw {Γ} : CBV Γ .draw N
  | gen {Γ : List Proper} {op t a} : ValueForm t → CBV (Γ.map (bump op)) t a → CBV Γ t (.all op a)
  | spec {Γ t a} (x : Argument) : CBV Γ t (.all x.operator a) → CBV Γ t (normalize x a)

theorem CBV.scope {Γ m a} (h : CBV Γ m a) : Scoped Γ.length m := by
  induction h with
  | var e => exact (List.getElem?_eq_some_iff.mp e).choose
  | lam _ ih | spec _ _ ih => exact ih
  | app _ _ ih jh => exact ⟨ih,jh⟩
  | draw => trivial
  | gen _ _ ih => simpa using ih

def typedNum (Γ : List Proper) : Deriv (N::Γ) (liftNum (.var 0)) (V N) := by
  let x := Proper.var 0
  let k := Proper.arr x .ground
  let b := Proper.arr (.arr x x) (.arr x x)
  apply Deriv.gen
  apply Deriv.lam
  apply Deriv.lam
  refine Deriv.app (.var (i := 0) rfl) ?_
  apply Deriv.lam
  apply Deriv.lam
  refine Deriv.app (a := x) (Deriv.app (a := k) (Deriv.app (a := .arr k k)
    (Deriv.spec (a := b) (.proper k) (.var (i := 4) rfl)) ?_) ?_) (.var (i := 1) rfl)
  · exact .lam (.lam (.app (.app (a := x) (.var (i := 5) rfl)
      (.var (i := 0) rfl)) (.var (i := 1) rfl)))
  · exact .lam (.app (a := x) (.var (i := 1) rfl) (.var (i := 0) rfl))

end Aperture.Pure

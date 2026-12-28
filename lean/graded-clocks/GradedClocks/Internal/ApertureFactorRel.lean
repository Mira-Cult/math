import GradedClocks.Internal.ApertureStencilWidth
import GradedClocks.Internal.ApertureOracleModel

/-! Relations on the two erased pure terms. Closure under head expansion
on either side suffices, so no quotient by full β conversion is needed. -/
namespace Aperture.Factor
open Aperture.Pure

structure Rel where
  holds : T → T → Prop
  left : ∀ {m n u}, Head m n → holds n u → holds m u
  right : ∀ {m n u}, Head m n → holds u n → holds u m

instance : CoeFun Rel (fun _ => T → T → Prop) := ⟨Rel.holds⟩

theorem headIff {m n t} (d : Head m n) : Sees m t ↔ Sees n t := by
  refine ⟨?_,Sees.beta d⟩
  intro h
  cases h with
  | stop | ask => cases d
  | beta e g => exact (e.det d) ▸ g

def rigid : Rel where
  holds m n := ∀ t, Sees m t ↔ Sees n t
  left h g t := (headIff h).trans (g t)
  right h g t := (g t).trans (headIff h).symm

def arr (A B : Rel) : Rel where
  holds f g := ∀ x y, A x y → B (.app f x) (.app g y)
  left h g x y e := B.left (.left h) (g x y e)
  right h g x y e := B.right (.left h) (g x y e)

def allR {α : Type} (f : α → Rel) : Rel where
  holds x y := ∀ a, f a x y
  left h g a := (f a).left h (g a)
  right h g a := (f a).right h (g a)

def Hom (A B : Rel) (d : T) := ∀ x y, A x y → B x (.app d y)

def family (F : Rel → Rel) (D : Rel) : Rel where
  holds x y := ∀ Y l r, Hom D Y l → Hom Y D r → F Y x (.app (.app y l) r)
  left h g Y l r a b := (F Y).left h (g Y l r a b)
  right h g Y l r a b := (F Y).right (.left (.left h)) (g Y l r a b)

def run (ρ : Pure.Env) (p : P) := sub ρ (label p)
theorem runSkip (ρ x p) : run (extend x ρ) (.skip p) = run ρ p := by
  unfold run
  rw [label,Pure.shift,subRen]
  rfl

theorem run3 (ρ x y w p) :
    run (extend w (extend y (extend x ρ))) (lift3 p) = run ρ p := by
  rw [lift3,runSkip,runSkip,runSkip]

theorem contract (ρ : Pure.Env) (b x : T) :
    Head (.app (sub ρ (.lam b)) x) (sub (extend x ρ) b) := by
  have e : extend x ρ = sub (extend x T.var) ∘ up ρ := by
    funext i; cases i with
    | zero => rfl
    | succ i => exact (dropShift x (ρ i)).symm
  rw [e,← subComp]
  exact .beta

theorem beta (ρ : Pure.Env) (p x) :
    Head (.app (run ρ (.lam p)) x) (run (extend x ρ) p) :=
  contract ρ (label p) x

variable {A B C D : Rel} {ρ : Pure.Env} {p q : P}
theorem identOK (ρ A) : Hom A A (run ρ ident) :=
  fun _ y h => A.right (beta ρ (.var 0) y) h

theorem compOK (g : Hom B C (run ρ q)) (f : Hom A B (run ρ p)) :
    Hom A C (run ρ (comp q p)) := by
  intro x y h
  apply C.right (beta _ _ _)
  change C x (.app (run (extend y ρ) (.skip q)) (.app (run (extend y ρ) (.skip p)) y))
  rw [runSkip,runSkip]
  exact g _ _ (f _ _ h)

theorem arrOK (f : Hom B A (run ρ p)) (g : Hom C D (run ρ q)) :
    Hom (arr A C) (arr B D) (run ρ (arrMap p q)) := by
  intro x y h
  apply (arr B D).right (beta _ _ _)
  intro m n e
  apply D.right (beta _ _ _)
  let σ := extend n (extend y ρ)
  change D _ (.app (run σ (.skip (.skip q))) (.app y (.app (run σ (.skip (.skip p))) n)))
  simp only [σ,runSkip]
  exact g _ _ (h _ _ (f _ _ e))

theorem allOK {α : Type} {U V : α → Rel} (op : Bool)
    (f : ∀ i, Hom (U i) (V i) (run ρ p)) :
    Hom (allR U) (allR V) (run ρ (allMap op p)) := by
  intro x y h
  apply (allR V).right (beta _ _ _)
  intro i
  change V i x (.app (run (extend y ρ) (.skip p)) y)
  rw [runSkip]
  exact f i _ _ (h i)

theorem neutralOK {F : Rel → Rel} (f : Hom A B (run ρ p)) (g : Hom B A (run ρ q)) :
    Hom (family F A) (family F B) (run ρ (neutral p q)) := by
  intro x y h
  apply (family F B).right (beta _ _ _)
  intro Y l r hl hr
  apply (F Y).right (.left (beta _ _ _))
  apply (F Y).right (beta _ _ _)
  let σ := extend r (extend l (extend y ρ))
  apply h Y (run σ (comp (.var 1) (lift3 p))) (run σ (comp (lift3 q) (.var 0)))
  · apply compOK (B := B) hl
    rw [run3]; exact f
  · apply compOK (B := B) _ hr
    rw [run3]; exact g

end Aperture.Factor

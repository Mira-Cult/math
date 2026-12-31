import OrderPotentialTypes
set_option autoImplicit false
namespace NativeLongAsk.OrderCPS
open NativeLongAsk OrderPotential

def C (R A : Ty) : Ty := .arr (.arr A R) R

/-- The pure value translation, parameterized by an opaque answer type.
All inserted constructors are proper arrows; no fresh higher kind. -/
def V (R : Ty) : Ty → Ty
  | .var i => .var i
  | .arr a b => .arr (V R a) (C R (V R b))
  | .all k b => .all k (C (R.ren (·+1)) (V (R.ren (·+1)) b))
  | .lam k b => .lam k (V (R.ren (·+1)) b)
  | .app f a => .app (V R f) (V R a)

theorem cKinded {Δ : List Kind} {R A : Ty}
    (hR : Kinded Δ R .star) (hA : Kinded Δ A .star) : Kinded Δ (C R A) .star :=
  .arr (.arr hA hR) hR

theorem vKinded {Δ : List Kind} {R A : Ty} {k : Kind}
    (h : Kinded Δ A k) (hR : Kinded Δ R .star) : Kinded Δ (V R A) k := by
  induction h generalizing R with
  | var h => exact .var h
  | arr _ _ ia ib => exact .arr (ia hR) (cKinded hR (ib hR))
  | all h ih =>
    exact .all (cKinded (kindWeak hR _) (ih (kindWeak hR _)))
  | lam h ih => exact .lam (ih (kindWeak hR _))
  | app _ _ iff ia => exact .app (iff hR) (ia hR)

theorem cGraded {g : Nat} {Δ : List Kind} {R A : Ty}
    (hR : Graded g Δ R .star) (hA : Graded g Δ A .star) : Graded g Δ (C R A) .star :=
  .arr (.arr hA hR) hR

theorem vGraded {g : Nat} {Δ : List Kind} {R A : Ty} {k : Kind}
    (h : Graded g Δ A k) (hR : Graded g Δ R .star) : Graded g Δ (V R A) k := by
  induction h generalizing R with
  | var h a => exact .var h a
  | arr _ _ ia ib => exact .arr (ia hR) (cGraded hR (ib hR))
  | all a _ ih => exact .all a (cGraded (hR.weak _) (ih (hR.weak _)))
  | lam a _ ih => exact .lam a (ih (hR.weak _))
  | app _ _ iff ia => exact .app (iff hR) (ia hR)

theorem vRen (R A : Ty) (r : Nat→Nat) :
    V (R.ren r) (A.ren r) = (V R A).ren r := by
  induction A generalizing R r with
  | var => rfl
  | arr a b ia ib => simp [V,C,Ty.ren,ia,ib]
  | all k b ih =>
    simp only [V,C,Ty.ren]
    have eq : (R.ren r).ren (·+1) = (R.ren (·+1)).ren (upRen r) := by
      rw [Ty.ren_comp,Ty.ren_comp]; rfl
    rw [eq,ih]
  | lam k b ih =>
    simp only [V,Ty.ren]
    have eq : (R.ren r).ren (·+1) = (R.ren (·+1)).ren (upRen r) := by
      rw [Ty.ren_comp,Ty.ren_comp]; rfl
    rw [eq,ih]
  | app f a iff ia => simp [V,Ty.ren,iff,ia]

/-- Simultaneous substitution: the translated substitution agrees on
all source variables, and transports the answer type independently.
This formulation supports an extra free answer variable. -/
theorem vSub (R A R' : Ty) (f s : Nat→Ty)
    (hr : R.sub s=R') (hf : ∀ i, V R' (f i)=s i) :
    V R' (A.sub f) = (V R A).sub s := by
  induction A generalizing R R' f s with
  | var i => exact hf i
  | arr a b ia ib => simp [V,C,Ty.sub,ia _ _ _ _ hr hf,ib _ _ _ _ hr hf,hr]
  | all k b ih =>
    simp only [V,C,Ty.sub]
    have er : (R.ren (·+1)).sub (Ty.upSub s) = R'.ren (·+1) := by
      rw [Ty.sub_lift,hr]
    have hs : ∀ i, V (R'.ren (·+1)) (Ty.upSub f i) = Ty.upSub s i := by
      intro i
      cases i with
      | zero => rfl
      | succ i =>
        change V (R'.ren (·+1)) ((f i).ren (·+1)) = (s i).ren (·+1)
        rw [vRen,hf]
    rw [er,ih _ _ _ _ er hs]
  | lam k b ih =>
    simp only [V,Ty.sub]
    have er : (R.ren (·+1)).sub (Ty.upSub s) = R'.ren (·+1) := by
      rw [Ty.sub_lift,hr]
    have hs : ∀ i, V (R'.ren (·+1)) (Ty.upSub f i) = Ty.upSub s i := by
      intro i
      cases i with
      | zero => rfl
      | succ i =>
        change V (R'.ren (·+1)) ((f i).ren (·+1)) = (s i).ren (·+1)
        rw [vRen,hf]
    exact congrArg (Ty.lam k) (ih _ _ _ _ er hs)
  | app a b ia ib => simp [V,Ty.sub,ia _ _ _ _ hr hf,ib _ _ _ _ hr hf]

theorem vPlug (R b a : Ty) :
    V R (b.plug a) = (V (R.ren (·+1)) b).plug (V R a) := by
  apply vSub
  · exact Ty.plug_lift R (V R a)
  · intro i
    cases i <;> rfl

theorem cStep {R a b : Ty} (h : TyStep a b) : TyStep (C R a) (C R b) :=
  .arrL (.arrL h)

theorem vStep {a b : Ty} (h : TyStep a b) (R : Ty) :
    TyStep (V R a) (V R b) := by
  induction h generalizing R with
  | beta k b a =>
    rw [vPlug]
    exact .beta _ _ _
  | arrL h ih => exact .arrL (ih R)
  | arrR h ih => exact .arrR (cStep (ih R))
  | all h ih => exact .all (cStep (ih _))
  | lam h ih => exact .lam (ih _)
  | appL h ih => exact .appL (ih R)
  | appR h ih => exact .appR (ih R)

theorem cEq {R a b : Ty} (h : TyEq a b) : TyEq (C R a) (C R b) := by
  induction h with
  | refl => exact .refl _
  | edge h => exact .edge (cStep h)
  | symm _ ih => exact .symm ih
  | trans _ _ ih₁ ih₂ => exact .trans ih₁ ih₂

theorem vEq {a b : Ty} (h : TyEq a b) (R : Ty) : TyEq (V R a) (V R b) := by
  induction h with
  | refl => exact .refl _
  | edge h => exact .edge (vStep h R)
  | symm _ ih => exact .symm ih
  | trans _ _ ih₁ ih₂ => exact .trans ih₁ ih₂

#print axioms vStep
#print axioms vEq
#print axioms vGraded
#print axioms vRen
#print axioms vSub
#print axioms vPlug
end NativeLongAsk.OrderCPS
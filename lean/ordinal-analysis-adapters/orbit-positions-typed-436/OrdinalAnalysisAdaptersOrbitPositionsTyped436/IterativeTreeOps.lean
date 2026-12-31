import OrdinalAnalysisAdaptersOrbitPositionsTyped436.IterativeExistentials
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1000000
namespace NativeLongAsk.IterativeCollapseTerms
open IterativeCollapseTypes OrderPotential OrderFormation OrderGradedTyping
variable {g : Nat} {Δ : List Kind} {Γ : List Ty} {P A R : Ty}

theorem foldPlug (p a r : Ty) :
    (arrows [.var 0,.arr (.var 0) (.var 0),.arr (.arr CN (.var 0)) (.var 0),
     arrows [CN,.arr (p.ren (·+1)) (.var 0)] (.var 0),a.ren (·+1)] (.var 0)).plug r =
    arrows [r,.arr r r,.arr (.arr CN r) r,arrows [CN,.arr p r] r,a] r := by
  have cn (f : Nat → Ty) : CN.sub f = CN := Ty.subClosed Ty.cnClosed (fun _ h => by omega)
  have hp := Ty.plug_lift p r
  have ha := Ty.plug_lift a r
  unfold Ty.plug at hp ha ⊢
  simp [arrowsSub,Ty.sub,cn,hp,ha]

def packageFold (p : Package g Δ Γ P A) (hR : Graded g Δ R .star)
    (z : Tm g Δ Γ R) (s : Tm g Δ Γ (.arr R R))
    (n : Tm g Δ Γ (.arr (.arr CN R) R))
    (h : Tm g Δ Γ (arrows [CN,.arr P R] R)) (x : Tm g Δ Γ A) : Tm g Δ Γ R :=
  let f := (p.fold.spec R hR).cast (foldPlug P A R)
  ((((f.app z).app s).app n).app h).app x

def lSuccFn : Tm g Δ Γ (.arr L L) := Tm.lam (LG _ _) (lSucc (Tm.var 0 rfl (LG _ _)))
def lNumFn : Tm g Δ Γ (.arr (.arr CN L) L) :=
  let h := Graded.arr (cnGraded g Δ) (LG g Δ)
  Tm.lam h (lNum (Tm.var 0 rfl h))
def lHighFn : Tm g Δ Γ (arrows [CN,.arr W L] L) :=
  let h := Graded.arr (WG g Δ) (LG g Δ)
  Tm.lam (cnGraded _ _) (Tm.lam h (lHigh (Tm.var 1 rfl (cnGraded _ _)) (Tm.var 0 rfl h)))

def lAdd (x y : Tm g Δ Γ L) : Tm g Δ Γ L :=
  lFold y (LG _ _) (.cons x (.cons lSuccFn (.cons lNumFn (.cons lHighFn .nil))))

def lAddFn : Tm g Δ Γ (arrows [L,L] L) :=
  Tm.lam (LG _ _) (Tm.lam (LG _ _) (lAdd (Tm.var 1 rfl (LG _ _)) (Tm.var 0 rfl (LG _ _))))

#print axioms packageFold
#print axioms lAdd
#print axioms lAddFn
end NativeLongAsk.IterativeCollapseTerms

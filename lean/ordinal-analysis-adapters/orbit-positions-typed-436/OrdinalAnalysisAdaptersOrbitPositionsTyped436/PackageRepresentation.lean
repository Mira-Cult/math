import OrdinalAnalysisAdaptersOrbitPositionsTyped436.GlobalTransport
import OrdinalAnalysisAdaptersOrbitPositionsTyped436.IterativeExistentials
set_option autoImplicit false
namespace NativeLongAsk.IterativeCollapseTerms
open OrderPotential OrderFormation OrderGradedTyping IterativeCollapseTypes
variable {g : Nat} {Δ : List Kind} {Γ : List Ty} {P A : Ty}

theorem mRen (r : Nat→Nat) (P A : Ty) : (M P A).ren r=M (P.ren r) (A.ren r) := by
  have eq (a : Ty) : a.ren r=a.sub (fun i=>.var (r i)) := by
    have h:=Ty.sub_ren a r Ty.var
    rw [Ty.sub_id] at h
    exact h
  rw [eq,mSub,←eq,←eq]

/-- Exact weakening of the finite lexical package data under one
proper-type binder; the M record retains its original field order. -/
def weakenPackage (m : Tm g Δ Γ (M P A)) :
    Tm g (.star::Δ) (Γ.map (fun x=>x.ren (·+1)))
      (M (P.ren (·+1)) (A.ren (·+1))) :=
  (m.weakType .star).cast (mRen (·+1) P A)

/-- Lift a represented package tree to the shared pure Church L type.
The supplied high input is specialized to exactly this lexical package. -/
def liftPackage (m : Tm g Δ Γ (M P A)) (hp : Graded g Δ P .star)
    (ha : Graded g Δ A .star) : Tm g Δ Γ (.arr A L) := by
  let H := Ty.arr P L
  have hH : Graded g Δ H .star := .arr hp (LG _ _)
  let high : Tm g Δ Γ (arrows [CN,H] L) := by
    let body : Tm g Δ (H::CN::Γ) L := by
      let j : Tm g Δ (H::CN::Γ) CN := Tm.var 1 rfl (cnGraded _ _)
      let child : Tm g Δ (H::CN::Γ) (.arr W L) := by
        let w : Tm g Δ (W::H::CN::Γ) W := Tm.var 0 rfl (WG _ _)
        let f : Tm g Δ (W::H::CN::Γ) H := Tm.var 1 rfl hH
        exact Tm.lam (WG _ _) (f.app (wApply w (weakenPrefix m [W,H,CN]) hp ha))
      exact lHigh j child
    exact Tm.lam (cnGraded _ _) (Tm.lam hH body)
  let src := Package.unpack (m.weak A) hp ha
  exact Tm.lam ha (packageFold src (LG _ _) lZero lSuccFn lNumFn
    (high.weak A) (Tm.var 0 rfl ha))

/-- Packing a represented coordinate at tag b into the global W type.
The hidden target types are lexical binders. The forward map is obtained
from the decorated source index at b and specializes to that exact
source/target pair, not to a recursively defined universal tree type. -/
def packCoordinate (m : Tm g Δ Γ (M P A)) (hp : Graded g Δ P .star)
    (ha : Graded g Δ A .star) (p : Tm g Δ Γ P) (b : Tm g Δ Γ CN) :
    Tm g Δ Γ W := by
  let Pd := Ty.var 1
  let Ad := Ty.var 0
  let Mt := M Pd Ad
  let D := Kind.star::Kind.star::Δ
  let C := Mt::((Γ.map (fun a=>a.ren (·+1))).map (fun a=>a.ren (·+1)))
  have hpD : Graded g D Pd .star := .var rfl (allowedStar _)
  have haD : Graded g D Ad .star := .var rfl (allowedStar _)
  have hpS := (hp.weak .star).weak .star
  have haS := (ha.weak .star).weak .star
  let ms := (weakenPackage (weakenPackage m)).weak Mt
  let mt : Tm g D C Mt := Tm.var 0 rfl (MG hpD haD)
  let src := Package.unpack ms hpS haS
  let tgt := Package.unpack mt hpD haD
  let ps := ((p.weakType .star).weakType .star).weak Mt
  let j : Tm g D C CN := ((b.weakType .star).weakType .star).weak Mt
  let maps := transportTable (src.index.app j) ms mt hpS haS hpD haD
  let forward := getForward (maps.app j) haS haD
  let old := (src.extract.app j).app ps
  let good := tgt.vec.app (forward.app old)
  let default := tgt.vec.app tgt.zero
  exact wAbstract (chooseNumeral (tgt.contains.app j) default good hpD)

/-- Copy from the common L type into any lexical package that contains the
requested tag. The wrapped higher callbacks are lifted with packCoordinate. -/
def copyCoordinate (a : Tm g Δ Γ L) (b : Tm g Δ Γ CN) : Tm g Δ Γ W := by
  let Pd := Ty.var 1
  let Ad := Ty.var 0
  let Mt := M Pd Ad
  let D := Kind.star::Kind.star::Δ
  let C := Mt::((Γ.map (fun a=>a.ren (·+1))).map (fun a=>a.ren (·+1)))
  have hp : Graded g D Pd .star := .var rfl (allowedStar _)
  have ha : Graded g D Ad .star := .var rfl (allowedStar _)
  let mt : Tm g D C Mt := Tm.var 0 rfl (MG hp ha)
  let tgt := Package.unpack mt hp ha
  let j : Tm g D C CN := ((b.weakType .star).weakType .star).weak Mt
  let x : Tm g D C L := ((a.weakType .star).weakType .star).weak Mt
  let H := Ty.arr W Ad
  have hH : Graded g D H .star := .arr (WG _ _) ha
  let high : Tm g D C (arrows [CN,H] Ad) := by
    let y : Tm g D (H::CN::C) CN := Tm.var 1 rfl (cnGraded _ _)
    let tgt' := Package.unpack (weakenPrefix mt [H,CN]) hp ha
    let callback : Tm g D (H::CN::C) (.arr Pd Ad) := by
      let K := Pd::H::CN::C
      let p : Tm g D K Pd := Tm.var 0 rfl hp
      let f : Tm g D K H := Tm.var 1 rfl hH
      exact Tm.lam hp (f.app (packCoordinate (weakenPrefix mt [Pd,H,CN]) hp ha p (y.weak Pd)))
    exact Tm.lam (cnGraded _ _) (Tm.lam hH ((tgt'.high.app y).app callback))
  let result := lFold x ha (.cons tgt.zero (.cons tgt.succ (.cons tgt.num (.cons high .nil))))
  exact wAbstract (chooseNumeral (tgt.contains.app j) (tgt.vec.app tgt.zero) (tgt.vec.app result) hp)

#print axioms packCoordinate
#print axioms copyCoordinate
end NativeLongAsk.IterativeCollapseTerms

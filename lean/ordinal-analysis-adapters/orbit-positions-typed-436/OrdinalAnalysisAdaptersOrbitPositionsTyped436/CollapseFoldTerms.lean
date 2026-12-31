import OrdinalAnalysisAdaptersOrbitPositionsTyped436.PackageRepresentation
import OrdinalAnalysisAdaptersOrbitPositionsTyped436.ParametricFunctionTerms
set_option autoImplicit false
namespace NativeLongAsk.IterativeCollapseTerms
open OrderPotential OrderFormation OrderGradedTyping IterativeCollapseTypes
open NativeLongAsk.ParametricPR.Typed (cn cnIter cnSucc CTy)
variable {g : Nat} {Δ : List Kind} {Γ : List Ty} {A : Ty}

def ScopeD (Δ : List Kind) := Kind.star::Kind.star::Δ
def ScopeC (Γ : List Ty) :=
  M (.var 1) (.var 0)::((Γ.map (fun a=>a.ren (·+1))).map (fun a=>a.ren (·+1)))
def intoWBody (t : Tm g Δ Γ A) : Tm g (ScopeD Δ) (ScopeC Γ) ((A.ren (·+1)).ren (·+1)) :=
  ((t.weakType .star).weakType .star).weak (M (.var 1) (.var 0))

theorem wPKind (g : Nat) (Δ : List Kind) : Graded g (ScopeD Δ) (.var 1) .star := .var rfl (allowedStar _)
theorem wAKind (g : Nat) (Δ : List Kind) : Graded g (ScopeD Δ) (.var 0) .star := .var rfl (allowedStar _)

def wPackageTerm (g : Nat) (Δ : List Kind) (Γ : List Ty) :
    Tm g (ScopeD Δ) (ScopeC Γ) (M (.var 1) (.var 0)) :=
  Tm.var 0 rfl (MG (wPKind _ _) (wAKind _ _))
def wPackage (g : Nat) (Δ : List Kind) (Γ : List Ty) :
    Package g (ScopeD Δ) (ScopeC Γ) (.var 1) (.var 0) :=
  Package.unpack (wPackageTerm _ _ _) (wPKind _ _) (wAKind _ _)

/-- The actual global one tree, copied via each supplied lexical package's
vector constructor. This is the initial tree of the high diagonal. -/
def oneW : Tm g Δ Γ W :=
  let m := wPackage g Δ Γ
  wAbstract (m.vec.app (m.succ.app m.zero))

def CollapseR : Ty := .arr CN W
theorem collapseRG (g : Nat) (Δ : List Kind) : Graded g Δ CollapseR .star :=
  .arr (cnGraded _ _) (WG _ _)

def collapseZero : Tm g Δ Γ CollapseR := by
  let C := CN::Γ
  let j : Tm g Δ C CN := Tm.var 0 rfl (cnGraded _ _)
  let m := wPackage g Δ C
  exact Tm.lam (cnGraded _ _) (wAbstract (m.vec.app (m.seed.app (intoWBody j))))

/-- Finite repetition of the collapsed child inside the target package:
the n-th branch repeats it n+1 times, using ordinary finite Church
iteration and the package addition operation. -/
def collapseSucc : Tm g Δ Γ (.arr CollapseR CollapseR) := by
  let C := CN::CollapseR::Γ
  let child : Tm g Δ C CollapseR := Tm.var 1 rfl (collapseRG _ _)
  let j : Tm g Δ C CN := Tm.var 0 rfl (cnGraded _ _)
  let m := wPackage g Δ C
  let D := ScopeD Δ
  let K := ScopeC C
  let hp:=wPKind g Δ
  let ha:=wAKind g Δ
  let mt:=wPackageTerm g Δ C
  let repeated : Tm g D K (.var 0) :=
    (m.extract.app (intoWBody j)).app (wApply ((intoWBody child).app (intoWBody j)) mt hp ha)
  let branch : Tm g D K (.arr CN (.var 0)) := by
    let ms := Package.unpack (mt.weak CN) hp ha
    let i : Tm g D (CN::K) CN := Tm.var 0 rfl (cnGraded _ _)
    let step : Tm g D (CN::K) (.arr (.var 0) (.var 0)) := by
      let m' := Package.unpack (weakenPrefix mt [.var 0,CN]) hp ha
      exact Tm.lam ha ((m'.add.app (Tm.var 0 rfl ha)).app (weakenPrefix repeated [.var 0,CN]))
    exact Tm.lam (cnGraded _ _) (cnIter (cnSucc i) ha step ms.zero)
  exact Tm.lam (collapseRG _ _) (Tm.lam (cnGraded _ _) (wAbstract (m.vec.app (m.num.app branch))))

def collapseNum : Tm g Δ Γ (.arr (.arr CN CollapseR) CollapseR) := by
  let F := Ty.arr CN CollapseR
  have hF : Graded g Δ F .star := .arr (cnGraded _ _) (collapseRG _ _)
  let C:=CN::F::Γ
  let children : Tm g Δ C F := Tm.var 1 rfl hF
  let j : Tm g Δ C CN := Tm.var 0 rfl (cnGraded _ _)
  let m:=wPackage g Δ C
  let D:=ScopeD Δ
  let K:=ScopeC C
  let hp:=wPKind g Δ
  let ha:=wAKind g Δ
  let mt:=wPackageTerm g Δ C
  let branch : Tm g D K (.arr CN (.var 0)) := by
    let ms:=Package.unpack (mt.weak CN) hp ha
    let i : Tm g D (CN::K) CN := Tm.var 0 rfl (cnGraded _ _)
    let sub := (((intoWBody children).weak CN).app i).app ((intoWBody j).weak CN)
    exact Tm.lam (cnGraded _ _) ((ms.extract.app ((intoWBody j).weak CN)).app (wApply sub (mt.weak CN) hp ha))
  exact Tm.lam hF (Tm.lam (cnGraded _ _) (wAbstract (m.vec.app (m.num.app branch))))

/-- High collapse handler. The retained high branch receives the exact
packed input coordinate. The collapsed case iterates global W values
w_0=oneW, w_{i+1}=f(w_i)(b) and extracts only the requested j-coordinate
in the target package. Thus forbidden higher coordinates are never
stored in a smaller package. -/
def collapseHigh (cmp : Tm g Δ Γ CTy) :
    Tm g Δ Γ (arrows [CN,.arr W CollapseR] CollapseR) := by
  let F:=Ty.arr W CollapseR
  have hF : Graded g Δ F .star := .arr (WG _ _) (collapseRG _ _)
  let C:=CN::F::CN::Γ
  let j : Tm g Δ C CN := Tm.var 0 rfl (cnGraded _ _)
  let f : Tm g Δ C F := Tm.var 1 rfl hF
  let b : Tm g Δ C CN := Tm.var 2 rfl (cnGraded _ _)
  let m:=wPackage g Δ C
  let D:=ScopeD Δ
  let K:=ScopeC C
  let hp:=wPKind g Δ
  let ha:=wAKind g Δ
  let mt:=wPackageTerm g Δ C
  let j' : Tm g D K CN:=intoWBody j
  let b' : Tm g D K CN:=intoWBody b
  let f' : Tm g D K F:=intoWBody f
  let ct : Tm g D K CTy:=intoWBody (weakenPrefix cmp [CN,F,CN])
  let retained : Tm g D K (.var 0) := by
    let high : Tm g D K (.arr (.var 1) (.var 0)) := by
      let p : Tm g D (.var 1::K) (.var 1) := Tm.var 0 rfl hp
      let ms:=Package.unpack (mt.weak (.var 1)) hp ha
      let w:=packCoordinate (mt.weak (.var 1)) hp ha p (b'.weak (.var 1))
      let z:=((f'.weak (.var 1)).app w).app (j'.weak (.var 1))
      exact Tm.lam hp ((ms.extract.app (j'.weak (.var 1))).app (wApply z (mt.weak (.var 1)) hp ha))
    exact (m.high.app b').app high
  let collapsed : Tm g D K (.var 0) := by
    let branch : Tm g D K (.arr CN (.var 0)) := by
      let ms:=Package.unpack (mt.weak CN) hp ha
      let i : Tm g D (CN::K) CN:=Tm.var 0 rfl (cnGraded _ _)
      let step : Tm g D (CN::K) (.arr W W) := by
        let w : Tm g D (W::CN::K) W:=Tm.var 0 rfl (WG _ _)
        exact Tm.lam (WG _ _) (((weakenPrefix f' [W,CN]).app w).app (weakenPrefix b' [W,CN]))
      let w:=cnIter i (WG _ _) step oneW
      let z:=((f'.weak CN).app w).app (j'.weak CN)
      exact Tm.lam (cnGraded _ _) ((ms.extract.app (j'.weak CN)).app (wApply z (mt.weak CN) hp ha))
    exact m.num.app branch
  let result:=chooseNumeral ((ct.app b').app j') collapsed retained ha
  exact Tm.lam (cnGraded _ _) (Tm.lam hF (Tm.lam (cnGraded _ _) (wAbstract (m.vec.app result))))

def collapseFold (x : Tm g Δ Γ L) (cmp : Tm g Δ Γ CTy) : Tm g Δ Γ CollapseR :=
  lFold x (collapseRG _ _) (.cons collapseZero (.cons collapseSucc (.cons collapseNum (.cons (collapseHigh cmp) .nil))))

#print axioms oneW
#print axioms collapseZero
#print axioms collapseSucc
#print axioms collapseNum
#print axioms collapseHigh
#print axioms collapseFold
end NativeLongAsk.IterativeCollapseTerms

import OrdinalAnalysisAdaptersOrbitPositionsTyped436.PackageTransport
import OrdinalAnalysisAdaptersOrbitPositionsTyped436.ParametricCompiler
import OrdinalAnalysisAdaptersOrbitPositionsTyped436.LazyChoose
import OrdinalAnalysisAdaptersOrbitPositionsTyped436.ParametricOps
set_option autoImplicit false
namespace NativeLongAsk.IterativeCollapseTerms
open OrderPotential OrderFormation OrderGradedTyping IterativeCollapseTypes
open NativeLongAsk.ParametricPR.Typed (cn cnIter VTy CTy compile)
open NativeLongAsk.ParametricPR (Expr)
variable {g : Nat} {Δ : List Kind} {Γ : List Ty} {Ps As Pt At A : Ty}

/-- A numerical comparison code which is zero exactly at equality. The
dummy external parameters are never called. -/
def numericEqualZero (x y : Tm g Δ Γ CN) : Tm g Δ Γ CN :=
  let v : Tm g Δ Γ VTy := Tm.lam (cnGraded _ _) (cn 0)
  let c : Tm g Δ Γ CTy := Tm.lam (cnGraded _ _) (Tm.lam (cnGraded _ _) (cn 0))
  compile (n:=2) (NativeLongAsk.ParametricPR.Ops.eqIf (.proj 0) (.proj 1) .zero
      (NativeLongAsk.ParametricPR.Ops.inc .zero)) v c (Fin.cases x (fun _=>y))

/-- Pure Church zero case at an arbitrary proper type. The alternatives
are term templates; the numerical iteration itself is finite. -/
def chooseNumeral (n : Tm g Δ Γ CN) (z s : Tm g Δ Γ A) (hA : Graded g Δ A .star) : Tm g Δ Γ A :=
  chooseNumeralLazy n z s hA

def MapTable (As At : Ty) : Ty := .arr CN (Maps As At)

theorem mapTableG (haS : Graded g Δ As .star) (haT : Graded g Δ At .star) :
    Graded g Δ (MapTable As At) .star := .arr (cnGraded _ _) (mapsG haS haT)

/-- A leaf has no admissible lower-domain input. Its default table has
constant zero maps, so invalid tags need not invoke a partial operation. -/
def defaultMapTable (mS : Tm g Δ Γ (M Ps As)) (mT : Tm g Δ Γ (M Pt At))
    (hpS : Graded g Δ Ps .star) (haS : Graded g Δ As .star)
    (hpT : Graded g Δ Pt .star) (haT : Graded g Δ At .star) :
    Tm g Δ Γ (MapTable As At) := by
  let src := Package.unpack (mS.weak CN) hpS haS
  let tgt := Package.unpack (mT.weak CN) hpT haT
  exact Tm.lam (cnGraded _ _) (mkMaps (Tm.lam haS (tgt.zero.weak As))
    (Tm.lam haT (src.zero.weak At)) haS haT)

/-- Extend the lower map table at the current tag; nonmatching queries
continue to the already folded table. -/
def extendMapsAt (mS : Tm g Δ Γ (M Ps As)) (mT : Tm g Δ Γ (M Pt At))
    (hpS : Graded g Δ Ps .star) (haS : Graded g Δ As .star)
    (hpT : Graded g Δ Pt .star) (haT : Graded g Δ At .star)
    (tag : Tm g Δ Γ CN) (low : Tm g Δ Γ (MapTable As At)) :
    Tm g Δ Γ (MapTable As At) := by
  let y : Tm g Δ (CN::Γ) CN := Tm.var 0 rfl (cnGraded _ _)
  let cur := localMaps (mS.weak CN) (mT.weak CN) hpS haS hpT haT (low.weak CN)
  exact Tm.lam (cnGraded _ _) (chooseNumeral (numericEqualZero (tag.weak CN) y) cur
    ((low.weak CN).app y) (mapsG haS haT))

/-- The complete mutual transport table, built by the actual decorated
J fold. At a limit the strict cover selects the folded child's table;
the high handler only invokes maps at smaller domains. -/
def transportTable (tree : Tm g Δ Γ J)
    (mS : Tm g Δ Γ (M Ps As)) (mT : Tm g Δ Γ (M Pt At))
    (hpS : Graded g Δ Ps .star) (haS : Graded g Δ As .star)
    (hpT : Graded g Δ Pt .star) (haT : Graded g Δ At .star) :
    Tm g Δ Γ (MapTable As At) := by
  let R := MapTable As At
  have hR := mapTableG haS haT
  let z : Tm g Δ Γ (.arr CN R) := by
    let j : Tm g Δ (CN::Γ) CN := Tm.var 0 rfl (cnGraded _ _)
    let ms := mS.weak CN
    let mt := mT.weak CN
    exact Tm.lam (cnGraded _ _) (extendMapsAt ms mt hpS haS hpT haT j
      (defaultMapTable ms mt hpS haS hpT haT))
  let s : Tm g Δ Γ (arrows [CN,R] R) := by
    let C := R::CN::Γ
    let j : Tm g Δ C CN := Tm.var 1 rfl (cnGraded _ _)
    let low : Tm g Δ C R := Tm.var 0 rfl hR
    exact Tm.lam (cnGraded _ _) (Tm.lam hR
      (extendMapsAt (weakenPrefix mS [R,CN]) (weakenPrefix mT [R,CN]) hpS haS hpT haT j low))
  let n : Tm g Δ Γ (arrows [CN,.arr CN CN,.arr CN R] R) := by
    let K := Ty.arr CN CN
    let F := Ty.arr CN R
    have hK := Graded.arr (cnGraded g Δ) (cnGraded g Δ)
    have hF := Graded.arr (cnGraded g Δ) hR
    let C := F::K::CN::Γ
    let j : Tm g Δ C CN := Tm.var 2 rfl (cnGraded _ _)
    let low : Tm g Δ C R := by
      let i : Tm g Δ (CN::C) CN := Tm.var 0 rfl (cnGraded _ _)
      let cover : Tm g Δ (CN::C) K := Tm.var 2 rfl hK
      let cs : Tm g Δ (CN::C) F := Tm.var 1 rfl hF
      exact Tm.lam (cnGraded _ _) ((cs.app (cover.app i)).app i)
    exact Tm.lam (cnGraded _ _) (Tm.lam hK (Tm.lam hF
      (extendMapsAt (weakenPrefix mS [F,K,CN]) (weakenPrefix mT [F,K,CN]) hpS haS hpT haT j low)))
  exact jFold tree hR (.cons z (.cons s (.cons n .nil)))

#print axioms numericEqualZero
#print axioms extendMapsAt
#print axioms transportTable
end NativeLongAsk.IterativeCollapseTerms

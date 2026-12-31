import OrdinalAnalysisAdaptersOrbitPositionsTyped436.IndexRecord
import OrdinalAnalysisAdaptersOrbitPositionsTyped436.GeneratedPackage
import OrdinalAnalysisAdaptersOrbitPositionsTyped436.TypedNumericCollapse
set_option autoImplicit false
namespace NativeLongAsk.IterativeCollapseTerms
open OrderPotential OrderFormation OrderGradedTyping IterativeCollapseTypes
open NativeLongAsk.ParametricPR.Typed (cn cnIter cnSucc VTy CTy compile cmpFn)
open NativeLongAsk.ParametricPR (Expr)
variable {g : Nat} {Δ : List Kind} {Γ : List Ty}

def DecorateR : Ty := .arr CN J
theorem decorateRG (g : Nat) (Δ : List Kind) : Graded g Δ DecorateR .star := .arr (cnGraded _ _) (JG _ _)

def decorateZero : Tm g Δ Γ DecorateR :=
  Tm.lam (cnGraded _ _) (jLeaf (cnSucc (Tm.var 0 rfl (cnGraded _ _))))

def decorateSucc (branch : Tm g Δ Γ BranchTable) :
    Tm g Δ Γ (.arr DecorateR DecorateR) := by
  let R:=DecorateR
  let C:=CN::R::Γ
  let a : Tm g Δ C CN:=Tm.var 0 rfl (cnGraded _ _)
  let child : Tm g Δ C R:=Tm.var 1 rfl (decorateRG _ _)
  let code:=(((weakenPrefix branch [CN,R]).app a).app (cn 0)).app (cn 0)
  exact Tm.lam (decorateRG _ _) (Tm.lam (cnGraded _ _) (jSucc (cnSucc a) (child.app code)))

/-- Numeric L-fold branch. At each requested raw code the exact structural
branch and cover tables determine an increasing sequence by the bounded
least-success normalizer. The folded L child is invoked at that precise
raw child number and paired with its actual code. -/
def decorateNum (branch : Tm g Δ Γ BranchTable) (cover : Tm g Δ Γ CoverTable)
    (rawCmp : Tm g Δ Γ CTy) : Tm g Δ Γ (.arr (.arr CN DecorateR) DecorateR) := by
  let R:=DecorateR
  let F:=Ty.arr CN R
  have hF:=Graded.arr (cnGraded g Δ) (decorateRG g Δ)
  let C:=CN::F::Γ
  let a : Tm g Δ C CN:=Tm.var 0 rfl (cnGraded _ _)
  let children : Tm g Δ C F:=Tm.var 1 rfl hF
  let branchFn:=((weakenPrefix branch [CN,F]).app a).app (cn 0)
  let coverFn:=(weakenPrefix cover [CN,F]).app a
  let rawCmp':=weakenPrefix rawCmp [CN,F]
  let labelCover : Tm g Δ C CoverFn := Tm.lam (cnGraded _ _) ((coverFn.weak CN).app (codeUnary Aperture.Code.pred (Tm.var 0 rfl (cnGraded _ _))))
  let childFn : Tm g Δ C IndexFn := by
    let n : Tm g Δ (CN::C) CN:=Tm.var 0 rfl (cnGraded _ _)
    let k:=normalizedChildIndex (rawCmp'.weak CN) (branchFn.weak CN) (coverFn.weak CN) n
    let code:=(branchFn.weak CN).app k
    exact Tm.lam (cnGraded _ _) (((children.weak CN).app k).app code)
  exact Tm.lam hF (Tm.lam (cnGraded _ _) (jLimit (cnSucc a) labelCover childFn))

/-- This branch is unreachable for a legal countable raw term. It is
nevertheless assigned a total pure default to keep the L fold total. -/
def decorateHighDefault : Tm g Δ Γ (arrows [CN,.arr W DecorateR] DecorateR) :=
  Tm.lam (cnGraded _ _) (Tm.lam (.arr (WG _ _) (decorateRG _ _)) decorateZero)

def decorateRaw (x : Tm g Δ Γ L) (branch : Tm g Δ Γ BranchTable)
    (cover : Tm g Δ Γ CoverTable) (rawCmp : Tm g Δ Γ CTy) : Tm g Δ Γ DecorateR :=
  lFold x (decorateRG _ _) (.cons decorateZero (.cons (decorateSucc branch)
    (.cons (decorateNum branch cover rawCmp) (.cons decorateHighDefault .nil))))

/-- Literal canonical tower child code. Repeated top principals are built
by finite Church iteration and the bottom principal is added afterwards. -/
def topChildCode (bottom top n : Tm g Δ Γ CN) : Tm g Δ Γ CN :=
  let step : Tm g Δ Γ (.arr CN CN) := Tm.lam (cnGraded _ _) (rawPrincipal (top.weak CN) (Tm.var 0 rfl (cnGraded _ _)))
  rawPrincipal bottom (cnIter n (cnGraded _ _) step (cn 0))

/-- Total pure decorated position lookup for the collapsed index. The
greatest position uses the canonical tower with explicit label bound;
proper positions are obtained by compiling their finite raw term to L
and folding it into an independent J representation. -/
def collapsedLookup (v : IndexView g Δ Γ) : Tm g Δ Γ IndexFn := by
  let rootTree := v.lookup.app v.top
  let u := generatedPackage rootTree v.mask v.cmp
  let domains := domainTable v.lookup v.cmp
  let branch := branchTable v.lookup v.cmp v.bottom
  let cover := coverTable v.lookup domains
  let rawCmp := rawCompareFn v.cmp
  let root : Tm g Δ Γ J := by
    let rootCover : Tm g Δ Γ CoverFn := Tm.lam (cnGraded _ _) (Tm.var 0 rfl (cnGraded _ _))
    let children : Tm g Δ Γ IndexFn := by
      let n : Tm g Δ (CN::Γ) CN:=Tm.var 0 rfl (cnGraded _ _)
      let raw:=topChildCode (v.bottom.weak CN) (v.top.weak CN) n
      let value:=finiteRawTree (u.weak CN) (v.cmp.weak CN) raw
      let dec:=decorateRaw value (branch.weak CN) (cover.weak CN) (rawCmp.weak CN)
      exact Tm.lam (cnGraded _ _) (dec.app raw)
    exact jLimit (cn 0) rootCover children
  let label : Tm g Δ (CN::Γ) CN:=Tm.var 0 rfl (cnGraded _ _)
  let raw:=codeUnary Aperture.Code.pred label
  let value:=finiteRawTree (u.weak CN) (v.cmp.weak CN) raw
  let dec:=decorateRaw value (branch.weak CN) (cover.weak CN) (rawCmp.weak CN)
  exact Tm.lam (cnGraded _ _) (chooseNumeral label (root.weak CN) (dec.app raw) (JG _ _))

/-- Dynamic bottom parameter in the literal target mask, so the pure T
operator takes an arbitrary supplied concrete decorated index rather
than baking its numerical bottom into the term. -/
def dynamicCollapseMask : Expr 2 :=
  let n : Expr 2:=.proj 0
  let b : Expr 2:=.proj 1
  let t:=NativeLongAsk.ParametricPR.Ops.one NativeLongAsk.ParametricPR.Ops.pred n
  let yes:=NativeLongAsk.ParametricPR.Ops.inc (.zero : Expr 2)
  let countable:=NativeLongAsk.ParametricPR.Ops.chooseZero t yes (NativeLongAsk.ParametricPR.Ops.eqIf (NativeLongAsk.ParametricPR.Ops.one NativeLongAsk.ParametricPR.Ops.first (NativeLongAsk.ParametricPR.Ops.one NativeLongAsk.ParametricPR.Ops.pred t)) b yes .zero)
  NativeLongAsk.ParametricPR.Ops.chooseZero n yes (NativeLongAsk.ParametricPR.Ops.eqIf (NativeLongAsk.ParametricPR.Ops.one (NativeLongAsk.ParametricPR.General.legalPR .cmp .mask) t) yes countable .zero)

def dynamicCollapsedMask (v : IndexView g Δ Γ) : Tm g Δ Γ VTy :=
  Tm.lam (cnGraded _ _) (compile dynamicCollapseMask (v.mask.weak CN) (v.cmp.weak CN)
    (Fin.cases (Tm.var 0 rfl (cnGraded _ _)) (fun _=>v.bottom.weak CN)))

def rawCollapsedCmp (v : IndexView g Δ Γ) : Tm g Δ Γ CTy :=
  cmpFn (NativeLongAsk.ParametricPR.General.collapsedRawCmp .cmp) v.mask v.cmp

/-- Actual pure typed T: every field of the concrete opaque index value is
a finite term. The mathematical representation proof is separate from
this checked construction. -/
def collapseIndexView (v : IndexView g Δ Γ) : IndexView g Δ Γ :=
  let mask := dynamicCollapsedMask v
  let cmp := cmpFn (NativeLongAsk.ParametricPR.General.pad .cmp .mask) mask (rawCollapsedCmp v)
  IndexView.mk (cn 1) (cn 0) mask cmp (collapsedLookup v)

def collapseIndexTerm (v : IndexView g Δ Γ) : Tm g Δ Γ IndexTy := (collapseIndexView v).pack

def pureT (g : Nat) (Δ : List Kind) (Γ : List Ty) : Tm g Δ Γ (.arr IndexTy IndexTy) :=
  Tm.lam (indexTyG _ _) (collapseIndexTerm (IndexView.unpack (Tm.var 0 rfl (indexTyG _ _))))

#print axioms decorateNum
#print axioms decorateRaw
#print axioms collapsedLookup
#print axioms dynamicCollapsedMask
#print axioms collapseIndexTerm
#print axioms pureT
end NativeLongAsk.IterativeCollapseTerms

import OrdinalAnalysisAdaptersOrbitPositionsTyped436.IndexViewRepresentation
import OrdinalAnalysisAdaptersOrbitPositionsTyped436.RawDecoratedTerms
import OrdinalAnalysisAdaptersOrbitPositionsTyped436.RawBranchNumeric
import OrdinalAnalysisAdaptersOrbitPositionsBuchholz436.OmegaOrbitSeed
import OrdinalAnalysisAdaptersOrbitPositionsBuchholz436.GeneralIndexPresentation
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option linter.unusedSimpArgs false
namespace NativeLongAsk.IterativeCollapseTerms
open NativeLazyReceipt NativeQuery.NativeSelectedSemantics
open NativeLongAsk.ParametricPR NativeLongAsk.ParametricPR.Typed
open NativeLongAsk.OrderSemantic.OrbitPosition
open NativeQuery.NativeChurchBuilders (PairType)
open ClassicalBuchholz.GeneralNumeric
open Aperture.Bridge Aperture.Code Aperture.Batch
open OrderPotential OrderFormation OrderGradedTyping IterativeCollapseTypes
variable {g : Nat} {Δ : List Kind} {Γ : List Ty}

def omegaPosPR : PR 1 := chooseZero (.proj 0) (constant 1)
  (inc (pair (one pred (.proj 0)) (constant 1)))
def omegaRankPR : PR 1 := chooseZero (one second (one pred (.proj 0))) .zero
  (inc (one first (one pred (.proj 0))))

theorem omegaPosPREval (n : Nat) : unary omegaPosPR n=omegaPos n := by
  unfold unary omegaPosPR
  simp only [runChoose,runConstant,runInc,runPair,runOne,runPred]
  cases n <;> rfl
theorem omegaRankPREval (n : Nat) : unary omegaRankPR n=omegaRank n := by
  unfold unary omegaRankPR omegaRank
  simp only [runChoose,runInc,runOne,runSecond,runFirst,runPred]
  rfl

def omegaLadderTy : Ty := record [CN,J]
theorem omegaLadderFields (g : Nat) (Δ : List Kind) : ∀ a∈[CN,J],Graded g Δ a .star := by
  intro a h;simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl
  · exact cnGraded _ _
  · exact JG _ _
theorem omegaLadderG (g : Nat) (Δ : List Kind) : Graded g Δ omegaLadderTy .star :=
  recordG (omegaLadderFields _ _)
def omegaLadderMk (n : Tm g Δ Γ CN) (j : Tm g Δ Γ J) : Tm g Δ Γ omegaLadderTy :=
  mkRecord (.cons n (.cons j .nil)) (omegaLadderFields _ _)
def omegaLadderIdx (p : Tm g Δ Γ omegaLadderTy) : Tm g Δ Γ CN :=
  project p (.first _ _) (omegaLadderFields _ _)
def omegaLadderTree (p : Tm g Δ Γ omegaLadderTy) : Tm g Δ Γ J :=
  project p (.next (.first _ _)) (omegaLadderFields _ _)

def omegaLadderStep : Tm g Δ Γ (.arr omegaLadderTy omegaLadderTy) := by
  let p : Tm g Δ (omegaLadderTy::Γ) omegaLadderTy:=Tm.var 0 rfl (omegaLadderG _ _)
  let i:=cnSucc (omegaLadderIdx p)
  let j:=jSucc (codeUnary omegaPosPR i) (omegaLadderTree p)
  exact Tm.lam (omegaLadderG _ _) (omegaLadderMk i j)
def omegaLadder (n : Tm g Δ Γ CN) : Tm g Δ Γ J :=
  omegaLadderTree (cnIter n (omegaLadderG _ _) omegaLadderStep (omegaLadderMk (cn 0) (jLeaf (cn 1))))

def omegaSeedLookup : Tm g Δ Γ IndexFn := by
  let cover : Tm g Δ Γ CoverFn:=Tm.lam (cnGraded _ _) (cnSucc (codeUnary omegaRankPR (Tm.var 0 rfl (cnGraded _ _))))
  let children : Tm g Δ Γ IndexFn:=Tm.lam (cnGraded _ _) (omegaLadder (Tm.var 0 rfl (cnGraded _ _)))
  let root:=jLimit (cn 0) cover children
  let n : Tm g Δ (CN::Γ) CN:=Tm.var 0 rfl (cnGraded _ _)
  exact Tm.lam (cnGraded _ _) (chooseNumeral n (root.weak CN) (omegaLadder (codeUnary omegaRankPR n)) (JG _ _))

def omegaTypedView : IndexView g Δ Γ :=
  ⟨cn 1,cn 0,maskFn General.omegaValid dummyMask dummyCmp,cmpFn General.omegaCmp dummyMask dummyCmp,omegaSeedLookup⟩

def omegaTypedSeed : Tm 0 [] [] IndexTy := (omegaTypedView (g:=0) (Δ:=[]) (Γ:=[])).pack

#print axioms omegaPosPREval
#print axioms omegaRankPREval
#print axioms omegaTypedSeed
end NativeLongAsk.IterativeCollapseTerms

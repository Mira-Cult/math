import OrdinalAnalysisAdaptersOrbitPositionsTyped436.SelectedCollapseSuccRep
import OrdinalAnalysisAdaptersOrbitPositionsTyped436.SelectedDiagonalIteration
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2000000
set_option linter.unusedSimpArgs false
namespace NativeLongAsk.IterativeCollapseTerms
open IterativeCollapseTypes OrderPotential OrderFormation OrderGradedTyping NativeLazyReceipt
open NativeLongAsk.ParametricPR.Typed (CTy)
open NativeQuery.NativeSelectedSemantics

def HighF : Ty := .arr W CollapseR
def HighLexD : List Kind := [.star,.star]
def HighLexC : List Ty := [.var 1,M (.var 1) (.var 0),CN,HighF,CN]
theorem highPKind (g : Nat) : Graded g HighLexD (.var 1) .star := .var rfl (allowedStar _)
theorem highAKind (g : Nat) : Graded g HighLexD (.var 0) .star := .var rfl (allowedStar _)

/-- The actual lexical coordinate transport inside the retained high
branch. Its inputs are the local P coordinate, source package, and
parent label; positions are the original high-fold binders. -/
def highPackTemplate (g : Nat) : Term :=
  (packCoordinate (Tm.var (g:=g) (Δ:=HighLexD) (Γ:=HighLexC) 1 rfl (MG (highPKind _) (highAKind _)))
    (highPKind _) (highAKind _) (Tm.var 0 rfl (highPKind _)) (Tm.var 4 rfl (cnGraded _ _))).term

def highRetainBody (g : Nat) : Term :=
  rawExtractAt (.var 1) (.var 0) (.var 1) (.var 2)
    (rawWApplyAt (.var 1) (.var 0) (.app (.app (.var 3) (highPackTemplate g)) (.var 2)) (.var 1))
def highRetain (g : Nat) : Term :=
  .app (.app (rawPackageField (.var 1) (.var 0) (arrows [CN,.arr (.var 1) (.var 0)] (.var 0)) 3 (.var 0)) (.var 3))
    (.lam (.var 1) (highRetainBody g))
def highDiagonalBody : Term :=
  rawExtractAt (.var 1) (.var 0) (.var 1) (.var 2)
    (rawWApplyAt (.var 1) (.var 0) (.app (.app (.var 3)
      (diagonalIter (.var 0) (.var 3) (.var 4) (rawWAbstract rawOneBody))) (.var 2)) (.var 1))
def highDiagonal : Term :=
  .app (rawPackageField (.var 1) (.var 0) (.arr (.arr CN (.var 0)) (.var 0)) 6 (.var 0))
    (.lam CN highDiagonalBody)

def rawHighBody (g : Nat) (cmp : Term) : Term :=
  .app (rawPackageField (.var 1) (.var 0) (.arr (.var 0) (.var 1)) 2 (.var 0))
    (rawChooseLazy (.var 0) (.app (.app cmp (.var 3)) (.var 1)) highDiagonal (highRetain g))

theorem collapseHighRaw {g : Nat} (cmp : Tm g [] [] CTy) : (collapseHigh cmp).term =
    .lam CN (.lam HighF (.lam CN (rawWAbstract
      (rawHighBody g (lexShift (((cmp.term.ren (·+1)).ren (·+1)).ren (·+1))))))) := by
  rfl

#print axioms collapseHighRaw
end NativeLongAsk.IterativeCollapseTerms

import OrdinalAnalysisAdaptersPAClockReflection436.ProperCoreRead
import OrdinalAnalysisAdaptersPAClockReflection436.ProperOperatorPred
import PRALogic.ModelAutomation.ParametricCourse
set_option autoImplicit false
set_option warningAsError true
namespace PALogic.Spec.PA.Signed.Preproof
open Aperture.Bridge Aperture.Code Aperture.PRA Aperture.PRA.Packed
open scoped Aperture.PRA.Packed

/-- Only the actual nonrecursive source families are supplied externally.
The proper Acc/Cut/I/R/E nodes are dispatched by the shared finite course. -/
structure CoreLeafOps where
  rule : PR 2
  next : PR 2
  receipt : PR 2

def coreResult {k:Nat} (r p s:PR k):PR k := pair r (pair p s)
def resultRule : PR 1 := first
def resultNext : PR 1 := one first second
def resultReceipt : PR 1 := one second second

def compose7 {k:Nat}(f:PR 7)(a b c d e h i:PR k):PR k :=
  .comp f (Fin.cases a (Fin.cases b (Fin.cases c (Fin.cases d
    (Fin.cases e (Fin.cases h (Fin.cases i Fin.elim0)))))))
def dispatchOld (p i:PR 3):PR 3 :=
  let param:=PR.proj (0:Fin 3)
  let q:=one first param
  let tab:=one first (one second param)
  let N:=one second (one second param)
  lookupPrev (lookupPrev tab q p) (inc N) i

/-- In the cell interpreter, [q,(previous rows,N)] is the parameter.
Every requested old q' must be strictly below q, and j'≤N. -/
def dispatchCell (L:CoreLeafOps):PR 3 :=
  let param:=PR.proj (0:Fin 3)
  let j:=PR.proj (1:Fin 3)
  let q:=one first param
  let old:=dispatchOld
  let t:=one tag q
  let A:=one dataP q
  let u:=one auxP q
  let l:=one leftP q
  let r:=one rightP q
  let lj:=old l j
  let l0:=old l .zero
  let l1:=old l (constant 1)
  let rj:=old r j
  let r0:=old r .zero
  let r1:=old r (constant 1)
  let lr:=one resultRule lj
  let rr:=one resultRule rj
  let ip:=compose4 iPickPR u A lr j
  let ix:=old l ip
  let res:=absentPR A
  let resourceBranch:=chooseZero u (memberPR A) (memberPR (inc A))
  eqIf t (constant 1) (coreResult (ruleView .zero res A resourceBranch) q .zero)
    (eqIf t (constant 2) (coreResult (ruleView (constant 7) .zero A .zero) l u)
      (eqIf t (constant 3) (coreResult
        (ruleView (constant 6) A .zero (chooseZero j (one flipPR A) A))
        (chooseZero j l r) (one Aperture.PRA.LiteralDiagonal.StepDown.identityPR (one ordP q)))
        (eqIf t (constant 4) (coreResult
          (three iRulePR u A lr)
          (three logicalInvertPR u A (one resultNext ix))
          (one resultReceipt ix))
          (eqIf t (constant 5) (coreResult
            (three rRulePR A rr j)
            (compose7 rPredPR A l rr (one resultNext rj) (one resultNext r0) (one resultNext r1) j)
            (two rStepPR l (one resultReceipt rj)))
            (eqIf t (constant 6) (coreResult
              (one eRulePR lr)
              (compose4 ePredPR lr (one resultNext lj) (one resultNext l0) (one resultNext l1))
              (compose4 eStepPR lr (one resultNext lj) (one resultNext l0) (one resultReceipt lj)))
              (eqIf t (constant 7) (coreResult (two L.rule q j) (two L.next q j)
                (two L.receipt q j)) .zero))))))

def dispatchRow (L:CoreLeafOps):PR 3 :=
  let N:=PR.proj (0:Fin 3)
  let q:=PR.proj (1:Fin 3)
  let table:=PR.proj (2:Fin 3)
  two (paramTablePR (dispatchCell L)) (inc N) (pair q (pair table N))

/-- Bounded rectangular course: the outer coordinate runs over raw
proof codes ≤q, the inner coordinate over selected indices ≤q+j+1.
Fixed inversion indices are stored fields of an earlier finite code. -/
def dispatchBound : PR 2 := inc (add (.proj 0) (.proj 1))
def dispatchPR (L:CoreLeafOps):PR 2 :=
  let N:=dispatchBound
  let row:=two (paramCoursePR (dispatchRow L)) (.proj 0) N
  lookupPrev row (inc N) (.proj 1)

def coreRulePR (L:CoreLeafOps):PR 2:=one resultRule (dispatchPR L)
def corePredPR (L:CoreLeafOps):PR 2:=one resultNext (dispatchPR L)
def coreStepPR (L:CoreLeafOps):PR 2:=one resultReceipt (dispatchPR L)

#print axioms coreRulePR
#print axioms corePredPR
#print axioms coreStepPR
end PALogic.Spec.PA.Signed.Preproof

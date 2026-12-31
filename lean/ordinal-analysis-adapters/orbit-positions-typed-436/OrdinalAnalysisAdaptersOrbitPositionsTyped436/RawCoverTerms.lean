import OrdinalAnalysisAdaptersOrbitPositionsTyped436.RawBranchTerms
import OrdinalAnalysisAdaptersOrbitPositionsTyped436.ParametricFunctionTerms
set_option autoImplicit false
namespace NativeLongAsk.IterativeCollapseTerms
open OrderPotential OrderFormation OrderGradedTyping IterativeCollapseTypes
open NativeLongAsk.ParametricPR.Typed (cn cnIter cnSucc CTy VTy cmpFn numPairTy numPairG numPair numFst numSnd)
variable {g : Nat} {Δ : List Kind} {Γ : List Ty}

def CoverFn : Ty := .arr CN CN
def CoverTable : Ty := .arr CN CoverFn
theorem coverFnG (g : Nat) (Δ : List Kind) : Graded g Δ CoverFn .star := .arr (cnGraded _ _) (cnGraded _ _)
theorem coverTableG (g : Nat) (Δ : List Kind) : Graded g Δ CoverTable .star := .arr (cnGraded _ _) (coverFnG _ _)

/-- Literal finite structural cover recurrence. A list recurses through
matching heads, a limit-tag seed uses the supplied J cover, a repetition
uses the target code, and a collapsed high uses its argument code plus
one. No minimization or assumed ordinal descent enters. -/
def coverEntry (index : Tm g Δ Γ IndexFn) (domains : Tm g Δ Γ DomainFn)
    (n : Tm g Δ Γ CN) (tab : Tm g Δ Γ CoverTable) : Tm g Δ Γ CoverFn := by
  let C:=CN::Γ
  let d : Tm g Δ C CN:=Tm.var 0 rfl (cnGraded _ _)
  let n':=n.weak CN
  let tab':=tab.weak CN
  let i:=codeUnary nodeTagPR n'
  let a:=codeUnary nodeArgPR n'
  let t:=codeUnary nodeTailPR n'
  let k:=codeUnary nodeTagPR d
  let x:=codeUnary nodeArgPR d
  let s:=codeUnary nodeTailPR d
  let nd:=cnGraded g Δ
  let tailCase:=eqIf k i (eqIf x a ((tab'.app t).app s) (cn 0) nd) (cn 0) nd
  let base:=(descCover (tagDescriptor ((index.weak CN).app i))).app k
  let dk:=numFst ((domains.weak CN).app a)
  let nonzeroArg:=eqIf k i
    (eqIf dk (cn 0) (cn 0)
      (eqIf dk (cn 1) d (eqIf dk (cn 2) ((tab'.app a).app x) (cnSucc x) nd) nd) nd)
    (cn 0) nd
  let body:=chooseNumeral t (chooseNumeral a base nonzeroArg nd) tailCase nd
  exact Tm.lam nd (chooseNumeral n' (cn 0) (chooseNumeral d (cn 0) body nd) nd)

def coverTable (index : Tm g Δ Γ IndexFn) (domains : Tm g Δ Γ DomainFn) :
    Tm g Δ Γ CoverTable := by
  let step : Tm g Δ Γ (arrows [CN,CoverTable] CoverFn) := by
    let C:=CoverTable::CN::Γ
    let n : Tm g Δ C CN:=Tm.var 1 rfl (cnGraded _ _)
    let tab : Tm g Δ C CoverTable:=Tm.var 0 rfl (coverTableG _ _)
    exact Tm.lam (cnGraded _ _) (Tm.lam (coverTableG _ _)
      (coverEntry (weakenPrefix index [CoverTable,CN]) (weakenPrefix domains [CoverTable,CN]) n tab))
  exact Tm.lam (cnGraded _ _) (courseAt zeroFn (step.weak CN) (Tm.var 0 rfl (cnGraded _ _)) (coverFnG _ _))

/-- Raw structural comparison, unlike all-N padded index comparison.
Its literal PR expression is evaluated with the supplied tag comparator. -/
def rawCompareFn (cmp : Tm g Δ Γ CTy) : Tm g Δ Γ CTy :=
  cmpFn (NativeLongAsk.ParametricPR.General.comparePR .cmp) zeroFn cmp

/-- Bounded first-success search. The supplied bound is itself produced
by the preceding structural cover. State (cursor, answer+1) retains the
first success; no search beyond bound+1 is performed. -/
def leastAbove (rawCmp : Tm g Δ Γ CTy) (branchFn : Tm g Δ Γ CoverFn)
    (target bound : Tm g Δ Γ CN) : Tm g Δ Γ CN := by
  let P:=numPairTy
  have hP:=numPairG g Δ
  let step : Tm g Δ Γ (.arr P P) := by
    let p : Tm g Δ (P::Γ) P:=Tm.var 0 rfl hP
    let i:=numFst p
    let found:=numSnd p
    let test := (((rawCmp.weak P).app (target.weak P)).app ((branchFn.weak P).app i))
    let result:=chooseNumeral found (bitIf test (cnSucc i) (cn 0) (cnGraded _ _)) found (cnGraded _ _)
    exact Tm.lam hP (numPair (cnSucc i) result)
  let result:=numSnd (cnIter (cnSucc bound) hP step (numPair (cn 0) (cn 0)))
  exact codeUnary Aperture.Code.pred result

/-- Least-cover normalization produces the exact selected raw child
index, not only its order type. At step n compare the prior selected
code with the next raw code, use the explicit structural cover bound,
and perform bounded first-success search. -/
def normalizedChildIndex (rawCmp : Tm g Δ Γ CTy) (branchFn coverFn : Tm g Δ Γ CoverFn)
    (n : Tm g Δ Γ CN) : Tm g Δ Γ CN := by
  let P:=numPairTy
  have hP:=numPairG g Δ
  let step : Tm g Δ Γ (.arr P P) := by
    let p : Tm g Δ (P::Γ) P:=Tm.var 0 rfl hP
    let i:=numFst p
    let prior:=numSnd p
    let oldCode:=(branchFn.weak P).app prior
    let newCode:=(branchFn.weak P).app (cnSucc i)
    let target:=bitIf (((rawCmp.weak P).app oldCode).app newCode) newCode oldCode (cnGraded _ _)
    let bound:=(coverFn.weak P).app target
    let chosen:=leastAbove (rawCmp.weak P) (branchFn.weak P) target bound
    exact Tm.lam hP (numPair (cnSucc i) chosen)
  exact numSnd (cnIter n hP step (numPair (cn 0) (cn 0)))

#print axioms coverTable
#print axioms leastAbove
#print axioms normalizedChildIndex
end NativeLongAsk.IterativeCollapseTerms

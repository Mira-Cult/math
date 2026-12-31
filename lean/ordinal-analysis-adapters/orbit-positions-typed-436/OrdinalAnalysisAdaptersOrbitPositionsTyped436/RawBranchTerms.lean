import OrdinalAnalysisAdaptersOrbitPositionsTyped436.TagDescriptor
set_option autoImplicit false
namespace NativeLongAsk.IterativeCollapseTerms
open OrderPotential OrderFormation OrderGradedTyping IterativeCollapseTypes
open NativeLongAsk.ParametricPR.Typed (cn cnIter cnSucc CTy numPairTy numPairG numPair numFst numSnd)
variable {g : Nat} {Δ : List Kind} {Γ : List Ty}

def IndexFn : Ty := .arr CN J
def DomainPair : Ty := numPairTy
def DomainFn : Ty := .arr CN DomainPair
def BranchFn : Ty := arrows [CN,CN] CN
def BranchTable : Ty := .arr CN BranchFn
theorem indexFnG (g : Nat) (Δ : List Kind) : Graded g Δ IndexFn .star := .arr (cnGraded _ _) (JG _ _)
theorem domainFnG (g : Nat) (Δ : List Kind) : Graded g Δ DomainFn .star := .arr (cnGraded _ _) (numPairG _ _)
theorem branchFnG (g : Nat) (Δ : List Kind) : Graded g Δ BranchFn .star :=
  .arr (cnGraded _ _) (.arr (cnGraded _ _) (cnGraded _ _))
theorem branchTableG (g : Nat) (Δ : List Kind) : Graded g Δ BranchTable .star := .arr (cnGraded _ _) (branchFnG _ _)

def domainEmpty : Tm g Δ Γ DomainPair := numPair (cn 0) (cn 0)
def domainNumeric : Tm g Δ Γ DomainPair := numPair (cn 2) (cn 0)

/-- Numeric version of the literal domain grammar, computed from smaller
raw code entries and the actual decorated input tag descriptor. The kind
codes are 0 empty, 1 successor, 2 numeric, 3 high (second component tag). -/
def domainEntry (index : Tm g Δ Γ IndexFn) (cmp : Tm g Δ Γ CTy)
    (n : Tm g Δ Γ CN) (tab : Tm g Δ Γ DomainFn) : Tm g Δ Γ DomainPair := by
  let i := codeUnary nodeTagPR n
  let a := codeUnary nodeArgPR n
  let t := codeUnary nodeTailPR n
  let d := tagDescriptor (index.app i)
  let base := eqIf (descKind d) (cn 0) (numPair (cn 1) (cn 0))
    (eqIf (descKind d) (cn 1) (numPair (cn 3) (descPrev d)) domainNumeric (numPairG _ _))
    (numPairG _ _)
  let argdom := tab.app a
  let k := numFst argdom
  let μ := numSnd argdom
  let arg := eqIf k (cn 0) domainEmpty
    (eqIf k (cn 3) (bitIf ((cmp.app μ).app i) argdom domainNumeric (numPairG _ _))
      domainNumeric (numPairG _ _)) (numPairG _ _)
  let node := chooseNumeral t (chooseNumeral a base arg (numPairG _ _)) (tab.app t) (numPairG _ _)
  exact chooseNumeral n domainEmpty node (numPairG _ _)

def domainTable (index : Tm g Δ Γ IndexFn) (cmp : Tm g Δ Γ CTy) : Tm g Δ Γ DomainFn := by
  let P:=DomainFn
  let step : Tm g Δ Γ (arrows [CN,P] DomainPair) := by
    let C:=P::CN::Γ
    let n : Tm g Δ C CN := Tm.var 1 rfl (cnGraded _ _)
    let tab : Tm g Δ C P := Tm.var 0 rfl (domainFnG _ _)
    exact Tm.lam (cnGraded _ _) (Tm.lam (domainFnG _ _)
      (domainEntry (weakenPrefix index [P,CN]) (weakenPrefix cmp [P,CN]) n tab))
  exact Tm.lam (cnGraded _ _) (courseAt domainEmpty (step.weak CN) (Tm.var 0 rfl (cnGraded _ _)) (numPairG _ _))

def zeroBranch : Tm g Δ Γ BranchFn := Tm.lam (cnGraded _ _) (Tm.lam (cnGraded _ _) (cn 0))

/-- Finite raw-list repetition, implemented directly as a Church iterate
of the actual numerical raw constructor. -/
def repeatCodeTerm (i a n : Tm g Δ Γ CN) : Tm g Δ Γ CN :=
  let step : Tm g Δ Γ (.arr CN CN) := Tm.lam (cnGraded _ _)
    (rawCons (i.weak CN) (a.weak CN) (Tm.var 0 rfl (cnGraded _ _)))
  cnIter n (cnGraded _ _) step (cn 0)

/-- Parameterized raw branch at one code, expressed entirely in terms of
smaller-code branch functions. The high diagonal is finite Church
iteration of a *function* returned by the earlier syntax recursion. -/
def branchEntry (index : Tm g Δ Γ IndexFn) (cmp : Tm g Δ Γ CTy)
    (bottom : Tm g Δ Γ CN) (domains : Tm g Δ Γ DomainFn)
    (n : Tm g Δ Γ CN) (tab : Tm g Δ Γ BranchTable) : Tm g Δ Γ BranchFn := by
  let C:=CN::CN::Γ
  let k : Tm g Δ C CN:=Tm.var 1 rfl (cnGraded _ _)
  let value : Tm g Δ C CN:=Tm.var 0 rfl (cnGraded _ _)
  let n' := weakenPrefix n [CN,CN]
  let tab' := weakenPrefix tab [CN,CN]
  let idx' := weakenPrefix index [CN,CN]
  let cmp' := weakenPrefix cmp [CN,CN]
  let dom' := weakenPrefix domains [CN,CN]
  let bottom' := weakenPrefix bottom [CN,CN]
  let i:=codeUnary nodeTagPR n'
  let a:=codeUnary nodeArgPR n'
  let t:=codeUnary nodeTailPR n'
  let nv:=chooseNumeral k value (cn 0) (cnGraded _ _)
  let hv:=chooseNumeral k (cn 0) value (cnGraded _ _)
  let dt := tagDescriptor (idx'.app i)
  let base:=eqIf (descKind dt) (cn 0) (cn 0)
    (eqIf (descKind dt) (cn 1) hv (rawPrincipal (descChildren dt |>.app nv) (cn 0)) (cnGraded _ _))
    (cnGraded _ _)
  let ad := dom'.app a
  let dk := numFst ad
  let μ := numSnd ad
  let af := tab'.app a
  let ordinary := rawPrincipal i ((af.app k).app value)
  let repeated := repeatCodeTerm i ((af.app (cn 0)).app (cn 0)) (cnSucc nv)
  let diag : Tm g Δ C CN := by
    let step : Tm g Δ C (.arr CN CN) := Tm.lam (cnGraded _ _)
      (rawPrincipal (μ.weak CN) (((af.weak CN).app (cn 1)).app (Tm.var 0 rfl (cnGraded _ _))))
    let x:=cnIter nv (cnGraded _ _) step (rawPrincipal bottom' (cn 0))
    exact rawPrincipal i ((af.app (cn 1)).app x)
  let high := bitIf ((cmp'.app μ).app i) ordinary diag (cnGraded _ _)
  let nonzeroArg := eqIf dk (cn 0) (cn 0)
    (eqIf dk (cn 1) repeated (eqIf dk (cn 2) ordinary high (cnGraded _ _)) (cnGraded _ _))
    (cnGraded _ _)
  let tailCase := rawCons i a (((tab'.app t).app k).app value)
  let node := chooseNumeral t (chooseNumeral a base nonzeroArg (cnGraded _ _)) tailCase (cnGraded _ _)
  exact Tm.lam (cnGraded _ _) (Tm.lam (cnGraded _ _) (chooseNumeral n' (cn 0) node (cnGraded _ _)))

def branchTable (index : Tm g Δ Γ IndexFn) (cmp : Tm g Δ Γ CTy) (bottom : Tm g Δ Γ CN) :
    Tm g Δ Γ BranchTable := by
  let D:=domainTable index cmp
  let step : Tm g Δ Γ (arrows [CN,BranchTable] BranchFn) := by
    let C:=BranchTable::CN::Γ
    let n : Tm g Δ C CN:=Tm.var 1 rfl (cnGraded _ _)
    let tab : Tm g Δ C BranchTable:=Tm.var 0 rfl (branchTableG _ _)
    exact Tm.lam (cnGraded _ _) (Tm.lam (branchTableG _ _)
      (branchEntry (weakenPrefix index [BranchTable,CN]) (weakenPrefix cmp [BranchTable,CN])
        (weakenPrefix bottom [BranchTable,CN]) (weakenPrefix D [BranchTable,CN]) n tab))
  exact Tm.lam (cnGraded _ _) (courseAt zeroBranch (step.weak CN) (Tm.var 0 rfl (cnGraded _ _)) (branchFnG _ _))

#print axioms domainTable
#print axioms branchEntry
#print axioms branchTable
end NativeLongAsk.IterativeCollapseTerms

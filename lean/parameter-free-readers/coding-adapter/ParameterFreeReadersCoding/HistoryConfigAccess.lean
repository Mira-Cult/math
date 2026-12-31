import ParameterFreeReadersCoding.HistoryParentAccess
set_option autoImplicit false
namespace ParameterFreeReaders.Buchholz.ID.ND
open Aperture.Bridge ParameterFreeReaders.Numeric HistoryCone PRSource
variable {B : Bank} {truth : Nat → List Nat → Bool}

/-- This is the actual two-binder configuration accessibility row:
label then child. -/
def configOperatorAt (i step : Nat) : Formula :=
  .all (.all (.disj (.arith step [.var 0,.var 2,.var 1] false) (.row i (.var 0) true)))

theorem configClosureFormula (p : PR 3) (t : ParameterFreeReaders.Term) (i step : Nat)
    (hC : B.operator i=configOperatorAt i step) :
    (B.closureFailure i (reachOK p t)).neg =
      .all (.disj (stepT p t step (.var 0)).neg (reachOK p t)) := by
  rw [Bank.closureFailure,hC]
  simp only [configOperatorAt,Formula.replace,Formula.neg,Formula.neg_neg,↓reduceIte]
  have he : (reachOK p t).shiftParams=reachOK p t := rfl
  rw [←Formula.shiftParams,←Formula.shiftParams,he,he,he]
  rfl

/-- The cone invariant contains every accessible numerical
configuration. Its closure proof uses actual child label strong
induction and row closure at the history order. -/
def configReachProof (parity : GraphParity truth) (p : PR 3) (t : ParameterFreeReaders.Term)
    (hHist : HistParity truth p t) (i j lt eq step : Nat)
    (hLt : ∀ x y,truth lt [x,y]=true ↔ x<y) (hEq : ∀ x y,truth eq [x,y]=true ↔ x=y)
    (hStep : StepParity truth p step)
    (hB : B.operator 0=accessibilityOperatorAt 0 0) (hi : 0<B.operators.length)
    (hN : B.operator j=accessibilityOperatorAt j lt) (hj : j<B.operators.length)
    (hC : B.operator i=configOperatorAt i step) (hic : i<B.operators.length)
    (c : NTerm) : StandardProof B truth [(reachOK p t).at c,.row i c false] := by
  let F := reachOK p t
  have d : StandardProof B truth [(B.closureFailure i F).neg] := by
    rw [configClosureFormula p t i step hC]
    apply StandardProof.all [] _
    apply mergeDisj
    unfold reachOK
    apply StandardProof.all _ _
    apply mergeDisj
    simp only [List.map_cons,List.map_nil,Formula.neg_rename,stepTRename]
    exact parentAccessPoint parity p t hHist j lt eq step hLt hEq hStep hB hi hN hj (.var 0) (.var 1)
  apply StandardProof.cut _ (B.closureFailure i F)
  · exact .weaken (by simp [Sequent.Sub,F]) (.least i F c hic)
  · exact .weaken (by simp [Sequent.Sub]) d

#print axioms configReachProof
end ParameterFreeReaders.Buchholz.ID.ND

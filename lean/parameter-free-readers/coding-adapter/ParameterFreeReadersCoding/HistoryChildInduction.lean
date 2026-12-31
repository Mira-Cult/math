import ParameterFreeReadersCoding.HistoryChildAccess
set_option autoImplicit false
namespace ParameterFreeReaders.Buchholz.ID.ND
open Aperture.Bridge ParameterFreeReaders.Numeric HistoryCone PRSource
variable {B : Bank} {truth : Nat → List Nat → Bool}

def parentContext (p : PR 3) (t : ParameterFreeReaders.Term) (step : Nat) (h c : NTerm) : Sequent :=
  [(relationLiteral (reachPR p t) [h,c]).form false,(stepT p t step c).neg,
    (good h p t).neg,(relationLiteral (validPR p t) [h]).form false]

theorem parentContextRename (p : PR 3) (t : ParameterFreeReaders.Term) (step : Nat)
    (h c : NTerm) (r : Nat→Nat) :
    (parentContext p t step h c).map (Formula.rename r)=
      parentContext p t step (h.rename r) (c.rename r) := by
  simp only [parentContext,List.map_cons,List.map_nil,Formula.neg_rename,stepTRename,goodRename,relationRename]

def childAccessAtStep (parity : GraphParity truth) (p : PR 3) (t : ParameterFreeReaders.Term)
    (hHist : HistParity truth p t) (lt eq step : Nat)
    (hLt : ∀ x y,truth lt [x,y]=true ↔ x<y) (hEq : ∀ x y,truth eq [x,y]=true ↔ x=y)
    (hStep : StepParity truth p step)
    (hB : B.operator 0=accessibilityOperatorAt 0 0) (hi : 0<B.operators.length)
    (h c i : NTerm) :
    StandardProof B truth (childOKAt p t h i::(beforeChildren p t lt h i).neg::
      parentContext p t step h c) := by
  unfold childOKAt
  apply StandardProof.all _ _
  apply mergeDisj
  simp only [List.map_cons,Formula.neg_rename,beforeRename,parentContextRename]
  -- inner disjunction remains principal; reorder the first two formulas.
  let h' := h.rename Nat.succ
  let c' := c.rename Nat.succ
  let i' := i.rename Nat.succ
  let w := NTerm.var 0
  let G := graphLiteral childPR [h',i'] w
  let V := relationLiteral (validPR p t) [w]
  let P := Formula.row 0 w true
  let Γ := G.form false::(beforeChildren p t lt h' i').neg::parentContext p t step h' c'
  change StandardProof B truth (.disj (V.form false) P::Γ)
  apply mergeDisj
  exact .weaken (by simp [Sequent.Sub,Γ,childAccessContext,childOutsideContext,parentContext,G,V,P])
    (childAccessPoint parity p t hHist lt eq step hLt hEq hStep hB hi h' c' i' w)

theorem childClosureFormula (p : PR 3) (t : ParameterFreeReaders.Term) (j lt : Nat)
    (hN : B.operator j=accessibilityOperatorAt j lt) (h : NTerm) :
    (B.closureFailure j (childTemplate p t h)).neg =
      .all (.disj (beforeChildren p t lt (h.rename Nat.succ) (.var 0)).neg
        (childOKAt p t (h.rename Nat.succ) (.var 0))) := by
  rw [Bank.closureFailure,hN]
  simp only [accessibilityOperatorAt,Formula.replace,Formula.neg,Formula.neg_neg,↓reduceIte]
  rw [←Formula.shiftParams,Formula.shiftParams_at_var,childTemplateShift]
  rfl

def allChildrenAt (parity : GraphParity truth) (p : PR 3) (t : ParameterFreeReaders.Term)
    (hHist : HistParity truth p t) (j lt eq step : Nat)
    (hLt : ∀ x y,truth lt [x,y]=true ↔ x<y) (hEq : ∀ x y,truth eq [x,y]=true ↔ x=y)
    (hStep : StepParity truth p step)
    (hB : B.operator 0=accessibilityOperatorAt 0 0) (hi : 0<B.operators.length)
    (hN : B.operator j=accessibilityOperatorAt j lt) (hj : j<B.operators.length)
    (h c i : NTerm) : StandardProof B truth (childOKAt p t h i::parentContext p t step h c) := by
  let F := childTemplate p t h
  let Γ := childOKAt p t h i::parentContext p t step h c
  change StandardProof B truth Γ
  apply StandardProof.cut Γ (.row j i true)
  · exact .weaken (by simp [Sequent.Sub,Γ])
      (natAccAllAt (truth:=truth) j lt eq hN hj hLt hEq i)
  · apply StandardProof.cut _ (B.closureFailure j F)
    · have d := StandardProof.least (B:=B) (truth:=truth) j F i hj
      rw [childTemplateAt] at d
      exact .weaken (by simp [Sequent.Sub,Γ,Formula.neg]) d
    · have d : StandardProof B truth ((B.closureFailure j F).neg::parentContext p t step h c) := by
        rw [childClosureFormula p t j lt hN]
        apply StandardProof.all _ _
        apply mergeDisj
        rw [parentContextRename]
        exact childAccessAtStep parity p t hHist lt eq step hLt hEq hStep hB hi
          (h.rename Nat.succ) (c.rename Nat.succ) (.var 0)
      exact .weaken (by simp [Sequent.Sub,Γ,parentContext]) d

def allChildren (p : PR 3) (t : ParameterFreeReaders.Term) (h : NTerm) : Formula :=
  .all (childTemplate p t h)

theorem allChildrenRename (p : PR 3) (t : ParameterFreeReaders.Term) (h : NTerm) (r : Nat→Nat) :
    (allChildren p t h).rename r=allChildren p t (h.rename r) := by cases h <;> rfl

def allChildrenProof (parity : GraphParity truth) (p : PR 3) (t : ParameterFreeReaders.Term)
    (hHist : HistParity truth p t) (j lt eq step : Nat)
    (hLt : ∀ x y,truth lt [x,y]=true ↔ x<y) (hEq : ∀ x y,truth eq [x,y]=true ↔ x=y)
    (hStep : StepParity truth p step)
    (hB : B.operator 0=accessibilityOperatorAt 0 0) (hi : 0<B.operators.length)
    (hN : B.operator j=accessibilityOperatorAt j lt) (hj : j<B.operators.length)
    (h c : NTerm) : StandardProof B truth (allChildren p t h::parentContext p t step h c) := by
  unfold allChildren childTemplate
  apply StandardProof.all _ _
  rw [parentContextRename]
  exact allChildrenAt parity p t hHist j lt eq step hLt hEq hStep hB hi hN hj
    (h.rename Nat.succ) (c.rename Nat.succ) (.var 0)

#print axioms allChildrenProof
end ParameterFreeReaders.Buchholz.ID.ND

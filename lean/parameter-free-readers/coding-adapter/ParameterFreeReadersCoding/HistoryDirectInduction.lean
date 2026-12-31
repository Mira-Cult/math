import ParameterFreeReadersCoding.HistoryTopSource
import ParameterFreeReaders.BuchholzIDStrongInduction
set_option autoImplicit false
namespace ParameterFreeReaders.Buchholz.ID.ND
open Aperture.Bridge ParameterFreeReaders.Numeric HistoryCone PRSource
variable {B : Bank} {truth : Nat → List Nat → Bool}

def shiftTerm : Nat → NTerm → NTerm
  | 0,t=>t
  | k+1,t=>(shiftTerm k t).rename Nat.succ

theorem shiftChildTemplate (p : PR 3) (t : ParameterFreeReaders.Term) (h : NTerm) (k : Nat) :
    shiftFamily k (childTemplate p t h)=childTemplate p t (shiftTerm k h) := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [shiftFamily,ih,childTemplateShift,shiftTerm]

theorem shiftParent (p : PR 3) (t : ParameterFreeReaders.Term) (step : Nat) (h c : NTerm) (k : Nat) :
    shiftContext k (parentContext p t step h c)=parentContext p t step (shiftTerm k h) (shiftTerm k c) := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [shiftContext,ih,parentContextRename,shiftTerm]

/-- Exact earlier-child induction using only the ordinary induction
rule, no additional numerical accessibility row. -/
def allChildrenAtDirect (parity : GraphParity truth) (p : PR 3) (t : ParameterFreeReaders.Term)
    (hHist : HistParity truth p t) (lt eq step : Nat)
    (hLt : ∀ x y,truth lt [x,y]=true ↔ x<y) (hEq : ∀ x y,truth eq [x,y]=true ↔ x=y)
    (hStep : StepParity truth p step)
    (hB : B.operator 0=accessibilityOperatorAt 0 0) (hi : 0<B.operators.length)
    (h c i : NTerm) : StandardProof B truth (childOKAt p t h i::parentContext p t step h c) := by
  rw [←childTemplateAt p t h i]
  apply directStrongInduction lt _ _ hLt
  intro k x
  rw [shiftChildTemplate,shiftParent,childTemplateAt]
  change StandardProof B truth (childOKAt p t (shiftTerm k h) x::
    (beforeChildren p t lt (shiftTerm k h) x).neg::parentContext p t step (shiftTerm k h) (shiftTerm k c))
  exact childAccessAtStep parity p t hHist lt eq step hLt hEq hStep hB hi (shiftTerm k h) (shiftTerm k c) x

def allChildrenProofDirect (parity : GraphParity truth) (p : PR 3) (t : ParameterFreeReaders.Term)
    (hHist : HistParity truth p t) (lt eq step : Nat)
    (hLt : ∀ x y,truth lt [x,y]=true ↔ x<y) (hEq : ∀ x y,truth eq [x,y]=true ↔ x=y)
    (hStep : StepParity truth p step)
    (hB : B.operator 0=accessibilityOperatorAt 0 0) (hi : 0<B.operators.length)
    (h c : NTerm) : StandardProof B truth (allChildren p t h::parentContext p t step h c) := by
  unfold allChildren childTemplate
  apply StandardProof.all _ _
  rw [parentContextRename]
  exact allChildrenAtDirect parity p t hHist lt eq step hLt hEq hStep hB hi
    (h.rename Nat.succ) (c.rename Nat.succ) (.var 0)

theorem shiftPad (p : PR 3) (t : ParameterFreeReaders.Term) (lt : Nat) (k : Nat) :
    shiftFamily k (padOK p t lt (.var 0))=padOK p t lt (.var 0) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [shiftFamily,ih]; rfl

theorem shiftEmpty (k : Nat) : shiftContext k []=[] := by
  induction k with
  | zero => rfl
  | succ k ih => rw [shiftContext,ih]; rfl

def padAllDirect (parity : GraphParity truth) (p : PR 3) (t : ParameterFreeReaders.Term)
    (hHist : HistParity truth p t) (lt : Nat) (hLt : ∀ x y,truth lt [x,y]=true ↔ x<y)
    (hB : B.operator 0=accessibilityOperatorAt 0 0) (hi : 0<B.operators.length)
    (z : NTerm) : StandardProof B truth [padOK p t lt z] := by
  have he : (padOK p t lt (.var 0)).at z=padOK p t lt z := by cases z <;> rfl
  rw [←he]
  apply directStrongInduction lt _ [] hLt
  intro k x
  rw [shiftPad,shiftEmpty]
  have hx : (padOK p t lt (.var 0)).at x=padOK p t lt x := by cases x <;> rfl
  rw [hx]
  exact padStep parity p t hHist lt hLt hB hi x

def padPointDirect (parity : GraphParity truth) (p : PR 3) (t : ParameterFreeReaders.Term)
    (hHist : HistParity truth p t) (lt : Nat) (hLt : ∀ x y,truth lt [x,y]=true ↔ x<y)
    (hB : B.operator 0=accessibilityOperatorAt 0 0) (hi : 0<B.operators.length)
    (z : NTerm) : StandardProof B truth [.row 0 z true,.arith lt [.num 0,z] false,
      (relationLiteral (validPR p t) [z]).form true] := by
  let E := Formula.arith lt [.num 0,z] false
  let V := (relationLiteral (validPR p t) [z]).form true
  let P := Formula.row 0 z true
  apply StandardProof.cut _ (padOK p t lt z)
  · exact .weaken (by simp [Sequent.Sub]) (padAllDirect parity p t hHist lt hLt hB hi z)
  · change StandardProof B truth (.conj E.neg (.conj V.neg P.neg)::P::E::V::[])
    exact .conj _ _ _
      (.weaken (by simp [Sequent.Sub,Formula.neg_neg]) (.identity E.neg))
      (.conj _ _ _
        (.weaken (by simp [Sequent.Sub,Formula.neg_neg]) (.identity V.neg))
        (.weaken (by simp [Sequent.Sub,Formula.neg_neg]) (.identity P.neg)))

#print axioms allChildrenAtDirect
#print axioms padPointDirect
end ParameterFreeReaders.Buchholz.ID.ND

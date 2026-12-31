import ParameterFreeReadersCoding.HistoryArithmetic
set_option autoImplicit false
namespace ParameterFreeReaders.Buchholz.ID.ND
open Aperture.Bridge ParameterFreeReaders.Numeric HistoryCone PRSource
variable {B : Bank} {truth : Nat → List Nat → Bool}

def childOKAt (p : PR 3) (t : ParameterFreeReaders.Term) (h i : NTerm) : Formula :=
  .all (.disj ((graphLiteral childPR [h.rename Nat.succ,i.rename Nat.succ] (.var 0)).form false)
    (.disj ((relationLiteral (validPR p t) [.var 0]).form false) (.row 0 (.var 0) true)))

def beforeChildren (p : PR 3) (t : ParameterFreeReaders.Term) (lt : Nat) (h i : NTerm) : Formula :=
  .all (.disj (.arith lt [.var 0,i.rename Nat.succ] false)
    (childOKAt p t (h.rename Nat.succ) (.var 0)))

def childTemplate (p : PR 3) (t : ParameterFreeReaders.Term) (h : NTerm) : Formula :=
  childOKAt p t (h.rename Nat.succ) (.var 0)

theorem childTemplateAt (p : PR 3) (t : ParameterFreeReaders.Term) (h i : NTerm) :
    (childTemplate p t h).at i=childOKAt p t h i := by cases h <;> cases i <;> rfl

theorem childTemplateShift (p : PR 3) (t : ParameterFreeReaders.Term) (h : NTerm) :
    (childTemplate p t h).shiftParams=childTemplate p t (h.rename Nat.succ) := by cases h <;> rfl

def goodPoint (p : PR 3) (t : ParameterFreeReaders.Term) (h z : NTerm) :
    StandardProof B truth [.row 0 z true,(relationLiteral (outsidePR p t) [h,z]).form false,(good h p t).neg] := by
  let O := relationLiteral (outsidePR p t) [h,z]
  let P := Formula.row 0 z true
  let Γ := [P,O.form false]
  have d : StandardProof B truth ((good h p t).neg::Γ) := by
    unfold good
    apply StandardProof.ex _ _ z
    have he : ((Formula.disj ((relationLiteral (outsidePR p t) [h.rename Nat.succ,.var 0]).form false) (.row 0 (.var 0) true)).neg).at z = .conj (O.form true) P.neg := by cases h <;> cases z <;> rfl
    rw [he]
    apply StandardProof.conj
    · exact .weaken (by simp [Sequent.Sub,Γ,O,Atom.form,Formula.neg]) (.identity (O.form true))
    · exact .weaken (by simp [Sequent.Sub,Γ,P,Formula.neg_neg]) (.identity P.neg)
  exact .weaken (by simp [Sequent.Sub,Γ,O,P]) d

def childPoint (p : PR 3) (t : ParameterFreeReaders.Term) (h i w : NTerm) :
    StandardProof B truth [.row 0 w true,(graphLiteral childPR [h,i] w).form false,
      (relationLiteral (validPR p t) [w]).form false,(childOKAt p t h i).neg] := by
  let G := graphLiteral childPR [h,i] w
  let V := relationLiteral (validPR p t) [w]
  let P := Formula.row 0 w true
  let Γ := [P,G.form false,V.form false]
  have d : StandardProof B truth ((childOKAt p t h i).neg::Γ) := by
    unfold childOKAt
    apply StandardProof.ex _ _ w
    have he : ((Formula.disj ((graphLiteral childPR [h.rename Nat.succ,i.rename Nat.succ] (.var 0)).form false) (.disj ((relationLiteral (validPR p t) [.var 0]).form false) (.row 0 (.var 0) true))).neg).at w = .conj (G.form true) (.conj (V.form true) P.neg) := by cases h <;> cases i <;> cases w <;> rfl
    rw [he]
    apply StandardProof.conj
    · exact .weaken (by simp [Sequent.Sub,Γ,G,Atom.form,Formula.neg]) (.identity (G.form true))
    · apply StandardProof.conj
      · exact .weaken (by simp [Sequent.Sub,Γ,V,Atom.form,Formula.neg]) (.identity (V.form true))
      · exact .weaken (by simp [Sequent.Sub,Γ,P,Formula.neg_neg]) (.identity P.neg)
  exact .weaken (by simp [Sequent.Sub,Γ,G,V,P]) d

def beforeChildPoint (p : PR 3) (t : ParameterFreeReaders.Term) (lt : Nat) (h i j w : NTerm) :
    StandardProof B truth [.row 0 w true,(graphLiteral childPR [h,j] w).form false,
      (relationLiteral (validPR p t) [w]).form false,.arith lt [j,i] false,(beforeChildren p t lt h i).neg] := by
  let L := Formula.arith lt [j,i] true
  let C := childOKAt p t h j
  let Γ := [Formula.row 0 w true,(graphLiteral childPR [h,j] w).form false,
    (relationLiteral (validPR p t) [w]).form false,L.neg]
  have d : StandardProof B truth ((beforeChildren p t lt h i).neg::Γ) := by
    unfold beforeChildren
    apply StandardProof.ex _ _ j
    have he : ((Formula.disj (.arith lt [.var 0,i.rename Nat.succ] false) (childOKAt p t (h.rename Nat.succ) (.var 0))).neg).at j = .conj L C.neg := by cases h <;> cases i <;> cases j <;> rfl
    rw [he]
    apply StandardProof.conj
    · exact .weaken (by simp [Sequent.Sub,Γ]) (.identity L)
    · exact .weaken (by simp [Sequent.Sub,Γ,C]) (childPoint (B:=B) (truth:=truth) p t h j w)
  exact .weaken (by simp [Sequent.Sub,Γ,L,Formula.neg]) d

def reachPoint (p : PR 3) (t : ParameterFreeReaders.Term) (c h : NTerm) :
    StandardProof B truth [accessCone p t h,(relationLiteral (reachPR p t) [h,c]).form false,
      ((reachOK p t).at c).neg] := by
  let R := relationLiteral (reachPR p t) [h,c]
  let P := accessCone p t h
  let Γ := [P,R.form false]
  have d : StandardProof B truth (((reachOK p t).at c).neg::Γ) := by
    change StandardProof B truth ((Formula.ex _)::Γ)
    apply StandardProof.ex _ _ h
    have he : ((Formula.disj ((relationLiteral (reachPR p t) [.var 0,.var 1]).form false) (accessCone p t (.var 0))).subst (subLift (argSub c))).neg.at h = .conj (R.form true) P.neg := by cases c <;> cases h <;> rfl
    rw [he]
    exact .conj _ _ _
      (.weaken (by simp [Sequent.Sub,Γ,R,Atom.form,Formula.neg]) (.identity (R.form true)))
      (.weaken (by simp [Sequent.Sub,Γ,P,Formula.neg_neg]) (.identity P.neg))
  exact .weaken (by simp [Sequent.Sub,Γ,R,P]) d

#print axioms goodPoint
#print axioms childPoint
#print axioms beforeChildPoint
#print axioms reachPoint
end ParameterFreeReaders.Buchholz.ID.ND

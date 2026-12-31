import OrdinalAnalysisAdaptersBuchholzPi11Proof436.MatrixClosing

/-! Every actual arithmetic leaf of every finite-cut derivation is
handled by one literal matrix proof and its exact quantifier prefix. -/
set_option autoImplicit false
set_option maxHeartbeats 0
namespace ParameterFreeReaders.ObjectID.Named
open L2Logic.L2 L2Logic.ACA0.Context
open Aperture.PRA.Object (Tm Fm)
open ParameterFreeReaders.ObjectID.PRAModel
open Buchholz

/-- Exact numerical vocabulary used by the arithmetic matrices. -/
def AtomShape : Nat→List Argument→Prop
  | 0,[_]=>True
  | 0,[_,_]=>True
  | 0,[.lit _,_,_]=>True
  | 0,[.lit tag,_,_,_]=>tag≠0 ∧ tag≠13
  | 0,[.lit tag,_,_,_,_]=>tag≠0 ∧ tag≠13
  | 1,[_,_]=>True
  | 2,[_,_,_]=>True
  | 3,[_,_]=>True
  | _,_=>False

def AllAtomBridge : Prop := ∀ j xs,AtomShape j xs→MatrixBridge (.atom j xs)

private theorem pairCoverBridge (H : AllAtomBridge) (a p : Argument) (n : Nat) :
    MatrixBridge (pairCover a p n) := by
  induction n with
  | zero=>exact matrixBotBridge
  | succ n ih=>
    apply matrixImpBridge
    · exact matrixImpBridge ih matrixBotBridge
    · exact H _ _ (by simp [AtomShape])

macro "finishMatrix" h:ident : tactic =>
  `(tactic| all_goals (repeat' first | apply pairCoverBridge $h | apply matrixImpBridge | apply matrixBotBridge | (apply $h; first | exact True.intro | simp [AtomShape])))

theorem arithmeticReadyDerives (H : AllAtomBridge) {p : Formula}
    (a : ArithmeticReady p) :
    L2Logic.Pi11CA0.Derives (canonical actualAtoms [] [] p) := by
  have h := (canonicalSpec actualAtoms [] [] p (by simp)).1
  have ge : good [] := by simp [good]
  cases a with
  | natZero => exact natZeroLeaf _ _ h
  | natSucc => exact natSuccSplitLeaf _ _ ge h
  | noPred =>
    apply matrixClosed 1 [] (stripAll noPredecessorStatement) _ noPredecessorDerives ge h
    finishMatrix H
  | zeroEq =>
    apply matrixClosed 2 [] zeroEqualityNoPredMatrix _ zeroEqualityNoPredDerives ge h
    finishMatrix H
  | prefixBound =>
    apply matrixClosed 4 [] prefixBoundMatrix _ prefixBoundDerives ge h
    finishMatrix H
  | domainLegal =>
    apply matrixClosed 2 [] domainPrefixLegalMatrix _ domainPrefixLegalDerives ge h
    finishMatrix H
  | domainMember =>
    apply matrixClosed 3 [] domainPrefixMemberMatrix _ domainPrefixMemberDerives ge h
    finishMatrix H
  | extensionMember =>
    apply matrixClosed 4 [] domainExtensionMemberMatrix _ domainExtensionMemberDerives ge h
    finishMatrix H
  | appendPrefix =>
    apply matrixClosed 3 [] appendPrefixMatrix _ appendPrefixDerives ge h
    finishMatrix H
  | repeatBase =>
    apply matrixClosed 3 [] repeatBaseMatrix _ repeatBaseDerives ge h
    finishMatrix H
  | repeatStep =>
    apply matrixClosed 5 [.three repeatPrefixPR (.var 5) (.var 4) (.var 3)] repeatStepMatrix _ repeatStepDerives ge h
    finishMatrix H
  | head =>
    apply matrixClosed 1 [.one principalHeadPR (.var 1)] headMatrix _ headDerives ge h
    finishMatrix H
  | prefixExistence =>
    apply matrixClosed 4 [.two decomposeTailPR (.var 5) (.var 2),.two decomposeHeadPR (.var 5) (.var 2)] prefixMatrix _ prefixExistenceDerives ge h
    finishMatrix H
  | split =>
    apply matrixClosed 3 [
      .three splitTailPR (.var 6) (.var 5) (.var 4),
      .three splitHeadPR (.var 6) (.var 5) (.var 4),
      .three splitPrefixPR (.var 6) (.var 5) (.var 4),
      .three splitCountPR (.var 6) (.var 5) (.var 4)] splitBoundMatrix _ splitDerives ge h
    finishMatrix H
  | fLegal j =>
    apply matrixClosed 2 [] (fLegalBody j) _ (fLegalSourceDerives j) ge h
    finishMatrix H
  | fNested l j hj =>
    apply matrixClosed 3 [] (fNestedBody l j) _ (fNestedSourceDerives l j hj) ge h
    finishMatrix H
  | fCode j =>
    apply matrixClosed 2 [] (fCodeBody j) _ (fCodeSourceDerives j) ge h
    finishMatrix H
  | fBelow i j hij =>
    apply matrixClosed 2 [] (fBelowBody i j) _ (fBelowSourceDerives i j hij) ge h
    finishMatrix H
  | oMono i j hij =>
    apply matrixClosed 1 [] (stripAll (oMonoStatement i j)) _ (oMonoSourceDerives i j hij) ge h
    finishMatrix H
  | ltTrans =>
    apply matrixClosed 3 [] (stripAll ltTransStatement) _ ltTransSourceDerives ge h
    finishMatrix H
  | fGZero j =>
    apply matrixClosed 2 [] (stripAll (fGZeroStatement j)) _ (fGZeroSourceDerives j) ge h
    finishMatrix H
  | gZeroNested =>
    apply matrixClosed 3 [] (stripAll gZeroNestedStatement) _ gZeroNestedSourceDerives ge h
    finishMatrix H
  | gZeroBelow =>
    apply matrixClosed 2 [] (stripAll gZeroBelowStatement) _ gZeroBelowSourceDerives ge h
    finishMatrix H
  | pairCross i j hij =>
    apply matrixClosed 4 [] (pairCrossBody i j) _ (pairCrossSourceDerives i j hij) ge h
    finishMatrix H
  | pairOrder i =>
    apply matrixClosed 4 [] (pairOrderBody i) _ (pairOrderSourceDerives i) ge h
    finishMatrix H
  | ltBoundTrans b =>
    apply matrixClosed 2 [] (stripAll (ltBoundTransStatement b)) _ (ltBoundTransDerives b) ge h
    finishMatrix H
  | gBelowBound m k =>
    apply matrixClosed 2 [] (gBelowBoundBody m k) _ (gBelowBoundDerives m k) ge h
    finishMatrix H
  | cutTag m k =>
    apply matrixClosed 2 [.one Aperture.Code.second (.var 1)] (cutTagMatrix m k) _ (cutTagDerives m k) ge h
    finishMatrix H
  | cutLegal m k =>
    apply matrixClosed 3 [] (cutLegalMatrix m k) _ (cutLegalDerives m k) ge h
    finishMatrix H
  | rnTagCover m k =>
    apply matrixClosed 2 [.one Aperture.Code.second (.var 1)] (rnTagCoverMatrix m k) _ (rnTagCoverDerives m k) ge h
    finishMatrix H
  | lowF i =>
    apply matrixClosed 3 [] (lowFMatrix i) _ (lowFDerives i) ge h
    finishMatrix H
  | highLegal m k =>
    apply matrixClosed 3 [] (highLegalMatrix m k) _ (highLegalDerives m k) ge h
    finishMatrix H
  | highF j m hj =>
    apply matrixClosed 4 [] (highFMatrix j m) _ (highFDerives j m hj) ge h
    finishMatrix H

theorem finiteCutOfAtoms (H : AllAtomBridge) (m k : Nat) (hm : 0<m) :
    L2Logic.Pi11CA0.Derives (cutFormula m k) := by
  apply cutFormulaOfResidual m k hm
  intro a ha
  apply arithmeticReadyDerives H
  exact finiteCutArithmeticReady m k hm _ a (List.mem_filter.mp ha).1

#print axioms finiteCutOfAtoms
end ParameterFreeReaders.ObjectID.Named

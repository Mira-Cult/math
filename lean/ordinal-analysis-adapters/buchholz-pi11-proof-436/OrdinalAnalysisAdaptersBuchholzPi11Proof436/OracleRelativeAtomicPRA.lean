import OrdinalAnalysisAdaptersBuchholzPi11Proof436.PathMorePRA
import OrdinalAnalysisAdaptersBuchholzPi11Proof436.EnvironmentClausePRA
import OrdinalAnalysisAdaptersBuchholzPi11Proof436.RuntimeNumerals
import ParameterFreeReadersCoding.OracleClauseReadback
import ParameterFreeReadersCoding.OracleClauseCorrect
import ParameterFreeReadersCoding.OraclePrefixNonmember
import ParameterFreeReadersCoding.OracleTaskEntry
import ParameterFreeReadersCoding.OracleTagRead
import ParameterFreeReadersCoding.RelativeTableRules
import ParameterFreeReadersCoding.RelativePathAgreement
import ParameterFreeReadersCoding.OraclePrefixRules
import ParameterFreeReadersCoding.OracleRootCorrect
import ParameterFreeReadersCoding.OracleTaskExistential
import ParameterFreeReadersCoding.RelativePathEdgeTransport
import ParameterFreeReadersCoding.RelativePathArithmeticMore
import ParameterFreeReadersCoding.RelativePathRecordRules
set_option autoImplicit false
set_option maxRecDepth 4096
namespace ParameterFreeReaders.Buchholz.ID.Candidates
open Aperture.Bridge Aperture.Code Aperture.PRA Aperture.PRA.Packed Aperture.PRA.Packed.Rows Aperture.PRA.ParameterFreePathModel
open scoped Aperture.PRA.Packed
open _root_.ParameterFreeReaders.Buchholz.ID.PRSource
open _root_.ParameterFreeReaders.Buchholz.ID.ND (pathLookupPR pathSingletonPR pathExtendPR)
open ParameterFreeReaders.PackedWords (lengthPR)
attribute [local instance] Classical.propDecidable
variable (history : PR 2) (op : PR 3)

theorem eqTransPRA (x y z : NTerm) :
    ClauseProof history op [.arith eqSymbol [x,z] true,.arith eqSymbol [x,y] false,.arith eqSymbol [y,z] false] := by
  apply arithmeticImpModel history op _ [.arith eqSymbol [x,y] true,.arith eqSymbol [y,z] true] (by trivial) (by simp [Formula.arithmeticLiteral])
  intro M _ _ ν h
  exact (eqAtomModel history op x z ν).mpr (((eqAtomModel history op x y ν).mp (h _ (by simp))).trans
    ((eqAtomModel history op y z ν).mp (h _ (by simp))))

theorem eqSymPRA (x y : NTerm) :
    ClauseProof history op [.arith eqSymbol [y,x] true,.arith eqSymbol [x,y] false] := by
  apply arithmeticImpModel history op _ [.arith eqSymbol [x,y] true] (by trivial) (by simp [Formula.arithmeticLiteral])
  intro M _ _ ν h
  exact (eqAtomModel history op y x ν).mpr ((eqAtomModel history op x y ν).mp (h _ (by simp))).symm

theorem eqReflAtomicPRA (x : NTerm) : ClauseProof history op [.arith eqSymbol [x,x] true] := by
  apply clauseProofOfModel _ _ _ (by simp [Formula.arithmeticLiteral])
  intro M _ _ ν
  exact ⟨_,by simp,(eqAtomModel history op x x ν).mpr rfl⟩

theorem boundSuccLiftPRA (x y : NTerm) :
    ClauseProof history op [.arith ltSymbol [x,y.succ] true,.arith ltSymbol [x,y] false] := by
  apply arithmeticImpModel history op _ [.arith ltSymbol [x,y] true] (by trivial) (by simp [Formula.arithmeticLiteral])
  intro M _ _ ν h
  have hlt := (ltAtomModel history op x y ν).mp (h _ (by simp))
  apply (ltAtomModel history op x y.succ ν).mpr
  rw [modelNTermSucc]
  exact leTrans hlt (leStep _)

theorem eqSuccReflectPRA (x y : NTerm) :
    ClauseProof history op [.arith eqSymbol [x,y] true,.arith eqSymbol [x.succ,y.succ] false] := by
  apply arithmeticImpModel history op _ [.arith eqSymbol [x.succ,y.succ] true] (by trivial) (by simp [Formula.arithmeticLiteral])
  intro M _ _ ν h
  have he := (eqAtomModel history op x.succ y.succ ν).mp (h _ (by simp))
  rw [modelNTermSucc,modelNTermSucc] at he
  exact (eqAtomModel history op x y ν).mpr (Equations.inj _ _ he)

theorem nonzeroIsPosPRA (x : NTerm) :
    ClauseProof history op [.arith ltSymbol [.num 0,x] true,.arith eqSymbol [x,.num 0] true] := by
  apply clauseProofOfModel _ _ _ (by simp [Formula.arithmeticLiteral])
  intro M _ _ ν
  rcases casesZS ((praNTerm x).val ν) with h|⟨k,h⟩
  · exact ⟨_,by simp,(eqAtomModel history op x (.num 0) ν).mpr (by rw [modelNTermZero,h])⟩
  · refine ⟨_,by simp,(ltAtomModel history op (.num 0) x ν).mpr ?_⟩
    rw [modelNTermZero,h]
    exact leSucc (leZ _)

theorem eqToSuccLtPRA (x y : NTerm) :
    ClauseProof history op [.arith ltSymbol [x,y.succ] true,.arith eqSymbol [x,y] false] := by
  apply arithmeticImpModel history op _ [.arith eqSymbol [x,y] true] (by trivial) (by simp [Formula.arithmeticLiteral])
  intro M _ _ ν h
  have he := (eqAtomModel history op x y ν).mp (h _ (by simp))
  apply (ltAtomModel history op x y.succ ν).mpr
  rw [he,modelNTermSucc]
  exact leR _

theorem activeFromEqNumPRA (v a : NTerm) :
    ClauseProof history op [.arith ltSymbol [.num 0,v] true,.arith eqSymbol [v,a.succ] false] := by
  apply arithmeticImpModel history op _ [.arith eqSymbol [v,a.succ] true] (by trivial) (by simp [Formula.arithmeticLiteral])
  intro M _ _ ν h
  have he := (eqAtomModel history op v a.succ ν).mp (h _ (by simp))
  apply (ltAtomModel history op (.num 0) v ν).mpr
  rw [he,modelNTermZero,modelNTermSucc]
  exact leSucc (leZ _)

theorem activeNotZeroPRA (v : NTerm) :
    ClauseProof history op [.arith ltSymbol [.num 0,v] false,.arith eqSymbol [v,.num 0] false] := by
  apply arithmeticImpModel history op _ [.arith eqSymbol [v,.num 0] true] (by trivial) (by simp [Formula.arithmeticLiteral])
  intro M _ _ ν h
  have he := (eqAtomModel history op v (.num 0) ν).mp (h _ (by simp))
  apply (ltAtomNegModel history op (.num 0) v ν).mpr
  rw [he]
  exact notLT _

theorem ltNextEqualPRA (j k : NTerm) :
    ClauseProof history op [.arith eqSymbol [j,k] true,.arith ltSymbol [j,k.succ] false,.arith ltSymbol [j,k] true] := by
  apply arithmeticImpModel history op _ [.arith ltSymbol [j,k.succ] true,.arith ltSymbol [j,k] false] (by trivial) (by simp [Formula.arithmeticLiteral])
  intro M _ _ ν h
  have hj := (ltAtomModel history op j k.succ ν).mp (h _ (by simp))
  have hn := (ltAtomNegModel history op j k ν).mp (h _ (by simp))
  rw [modelNTermSucc] at hj
  exact (eqAtomModel history op j k ν).mpr ((ltOrEq (lePred hj)).resolve_left hn)

theorem impossibleZeroOnePRA (j : NTerm) :
    ClauseProof history op [.arith ltSymbol [.num 0,j] false,.arith ltSymbol [j,.num 1] false] := by
  apply clauseProofOfModel _ _ _ (by simp [Formula.arithmeticLiteral])
  intro M _ _ ν
  by_cases h : (praNTerm j).val ν<ₚ(praNTerm (.num 1)).val ν
  · have hj := h
    change S ((praNTerm j).val ν)≤ₚ(praNTerm ((NTerm.num 0).succ)).val ν at hj
    rw [modelNTermSucc,modelNTermZero] at hj
    rcases casesZS ((praNTerm j).val ν) with e|⟨k,e⟩
    · refine ⟨_,by simp,(ltAtomNegModel history op (.num 0) j ν).mpr ?_⟩
      rw [e,modelNTermZero]
      exact notLT _
    · rw [e] at hj
      exact False.elim (noSuccZ _ (lePred hj))
  · exact ⟨_,by simp,(ltAtomNegModel history op j (.num 1) ν).mpr h⟩

theorem lookupTransportTablePRA (x y j z : NTerm) :
    ClauseProof history op [graphAtom pathLookupPR [y,j] z,(graphAtom pathLookupPR [x,j] z).neg,.arith eqSymbol [x,y] false] := by
  apply arithmeticImpModel history op _ [graphAtom pathLookupPR [x,j] z,.arith eqSymbol [x,y] true] (by trivial) (by simp [graphAtom,Formula.arithmeticLiteral])
  intro M _ _ ν h
  have hz := (pathLookupGraphM history op x j z ν).mp (h _ (by simp))
  have he := (eqAtomModel history op x y ν).mp (h _ (by simp))
  exact (pathLookupGraphM history op y j z ν).mpr (by rwa [he] at hz)

theorem singletonInputTransportPRA (a b e : NTerm) :
    ClauseProof history op [graphAtom pathSingletonPR [b] e,(graphAtom pathSingletonPR [a] e).neg,.arith eqSymbol [a,b] false] := by
  apply arithmeticImpModel history op _ [graphAtom pathSingletonPR [a] e,.arith eqSymbol [a,b] true] (by trivial) (by simp [graphAtom,Formula.arithmeticLiteral])
  intro M _ _ ν h
  have he := (pathSingletonGraphM history op a e ν).mp (h _ (by simp))
  have hab := (eqAtomModel history op a b ν).mp (h _ (by simp))
  exact (pathSingletonGraphM history op b e ν).mpr (by rwa [hab] at he)

theorem taskExEnvEqPRA (x a b e u v : NTerm) :
    ClauseProof history op [.arith eqSymbol [u,v] true,.arith eqSymbol [x,a.succ] false,.arith eqSymbol [x,b.succ] false,
      (graphAtom envConsPR [a,e] u).neg,(graphAtom envConsPR [b,e] v).neg] := by
  apply arithmeticImpModel history op _ [.arith eqSymbol [x,a.succ] true,.arith eqSymbol [x,b.succ] true,graphAtom envConsPR [a,e] u,graphAtom envConsPR [b,e] v]
    (by trivial) (by simp [graphAtom,Formula.arithmeticLiteral])
  intro M _ _ ν h
  have ha := (eqAtomModel history op x a.succ ν).mp (h _ (by simp))
  have hb := (eqAtomModel history op x b.succ ν).mp (h _ (by simp))
  have hu := (envConsGraphM history op a e u ν).mp (h _ (by simp))
  have hv := (envConsGraphM history op b e v ν).mp (h _ (by simp))
  rw [modelNTermSucc] at ha hb
  have hab := Equations.inj _ _ (ha.symm.trans hb)
  exact (eqAtomModel history op u v ν).mpr (by rw [hu,hv,hab])


namespace PRAReady
variable {B : Bank} {truth : Nat→List Nat→Bool} {history : PR 2} {op : PR 3}


theorem eqTransClause (hEq : ∀ x y,truth eqSymbol [x,y]=true ↔ x=y) (x y z : NTerm) :
    PRAReady history op (ND.eqTransClause (B:=B) eqSymbol hEq x y z) := by
  intro A hA
  have he : A=[.arith eqSymbol [x,z] true,.arith eqSymbol [x,y] false,.arith eqSymbol [y,z] false] := by
    simpa [ND.eqTransClause,ND.guardedArithmetic,StandardProof.atomicRoster] using hA
  subst A
  exact eqTransPRA history op x y z

theorem eqSymClause (hEq : ∀ x y,truth eqSymbol [x,y]=true ↔ x=y) (u v : NTerm) :
    PRAReady history op (ND.eqSymClause (B:=B) eqSymbol hEq u v) := by
  intro A hA
  have he : A=[.arith eqSymbol [u,v] true,.arith eqSymbol [v,u] false] := by
    simpa [ND.eqSymClause,ND.guardedArithmetic,StandardProof.atomicRoster] using hA
  subst A
  exact eqSymPRA history op v u

theorem eqSuccReflect (hEq : ∀ x y,truth eqSymbol [x,y]=true ↔ x=y) (u v : NTerm) :
    PRAReady history op (ND.eqSuccReflect (B:=B) eqSymbol hEq u v) := by
  intro A hA
  have he : A=[.arith eqSymbol [u,v] true,.arith eqSymbol [u.succ,v.succ] false] := by
    simpa [ND.eqSuccReflect,ND.guardedArithmetic,StandardProof.atomicRoster] using hA
  subst A
  exact eqSuccReflectPRA history op u v

theorem boundSuccLift (hLt : ∀ x y,truth ltSymbol [x,y]=true ↔ x<y) (j k : NTerm) :
    PRAReady history op (ND.boundSuccLift (B:=B) ltSymbol hLt j k) := by
  intro A hA
  have he : A=[.arith ltSymbol [j,k.succ] true,.arith ltSymbol [j,k] false] := by
    simpa [ND.boundSuccLift,ND.guardedArithmetic,StandardProof.atomicRoster] using hA
  subst A
  exact boundSuccLiftPRA history op j k

theorem nonzeroIsPos (hLt : ∀ x y,truth ltSymbol [x,y]=true ↔ x<y) (hEq : ∀ x y,truth eqSymbol [x,y]=true ↔ x=y) (k : NTerm) :
    PRAReady history op (ND.nonzeroIsPos (B:=B) ltSymbol eqSymbol hLt hEq k) := by
  intro A hA
  have he : A=[.arith ltSymbol [.num 0,k] true,.arith eqSymbol [k,.num 0] true] := by
    simpa [ND.nonzeroIsPos,ND.guardedArithmetic,StandardProof.atomicRoster] using hA
  subst A
  exact nonzeroIsPosPRA history op k

theorem activeFromEqNum (hLt : ∀ x y,truth ltSymbol [x,y]=true ↔ x<y) (hEq : ∀ x y,truth eqSymbol [x,y]=true ↔ x=y) (v a : NTerm) :
    PRAReady history op (ND.activeFromEqNum (B:=B) ltSymbol eqSymbol hLt hEq v a) := by
  intro A hA
  have he : A=[.arith ltSymbol [.num 0,v] true,.arith eqSymbol [v,a.succ] false] := by
    simpa [ND.activeFromEqNum,ND.guardedArithmetic,StandardProof.atomicRoster,ND.active] using hA
  subst A
  exact activeFromEqNumPRA history op v a

theorem activeNotZero (hLt : ∀ x y,truth ltSymbol [x,y]=true ↔ x<y) (hEq : ∀ x y,truth eqSymbol [x,y]=true ↔ x=y) (v : NTerm) :
    PRAReady history op (ND.activeNotZero (B:=B) ltSymbol eqSymbol hLt hEq v) := by
  intro A hA
  have he : A=[.arith ltSymbol [.num 0,v] false,.arith eqSymbol [v,.num 0] false] := by
    simpa [ND.activeNotZero,ND.guardedArithmetic,StandardProof.atomicRoster,ND.active,Formula.neg] using hA
  subst A
  exact activeNotZeroPRA history op v

theorem ltNextEqual (hLt : ∀ x y,truth ltSymbol [x,y]=true ↔ x<y) (hEq : ∀ x y,truth eqSymbol [x,y]=true ↔ x=y) (j k : NTerm) :
    PRAReady history op (ND.ltNextEqual (B:=B) ltSymbol eqSymbol hLt hEq j k) := by
  intro A hA
  have he : A=[.arith eqSymbol [j,k] true,.arith ltSymbol [j,k.succ] false,.arith ltSymbol [j,k] true] := by
    simpa [ND.ltNextEqual,ND.guardedArithmetic,StandardProof.atomicRoster] using hA
  subst A
  exact ltNextEqualPRA history op j k

theorem pathLookupStepForward (parity : GraphParity truth) (hLt : ∀ x y,truth ltSymbol [x,y]=true ↔ x<y) (u x v n j y : NTerm) :
    PRAReady history op (ND.pathLookupStepForward (B:=B) parity ltSymbol hLt u x v n j y) := by
  intro A hA
  have he : A=[graphAtom pathLookupPR [v,j] y,(graphAtom lengthPR [u] n).neg,(graphAtom pathExtendPR [u,x] v).neg,(graphAtom pathLookupPR [u,j] y).neg,.arith ltSymbol [j,n] false] := by
    simpa [ND.pathLookupStepForward,ND.guardedArithmetic,StandardProof.atomicRoster] using hA
  subst A
  exact pathLookupForwardPRA history op u x v n j y

theorem pathLookupStepNew (parity : GraphParity truth) (u x v n : NTerm) :
    PRAReady history op (ND.pathLookupStepNew (B:=B) parity u x v n) := by
  intro A hA
  have he : A=[graphAtom pathLookupPR [v,n] x,(graphAtom lengthPR [u] n).neg,(graphAtom pathExtendPR [u,x] v).neg] := by
    simpa [ND.pathLookupStepNew,ND.guardedArithmetic,StandardProof.atomicRoster] using hA
  subst A
  exact pathLookupNewPRA history op u x v n

theorem ltSuccDrop (hLt : ∀ x y,truth ltSymbol [x,y]=true ↔ x<y) (x y : NTerm) :
    PRAReady history op (ND.ltSuccDrop (B:=B) ltSymbol hLt x y) := by
  intro A hA
  have he : A=[.arith ltSymbol [x,y] true,.arith ltSymbol [x.succ,y] false] := by
    simpa [ND.ltSuccDrop,ND.guardedArithmetic,StandardProof.atomicRoster] using hA
  subst A
  exact ltSuccDropPRA history op x y

theorem ltSuccReflect (hLt : ∀ x y,truth ltSymbol [x,y]=true ↔ x<y) (x y : NTerm) :
    PRAReady history op (ND.ltSuccReflect (B:=B) ltSymbol hLt x y) := by
  intro A hA
  have he : A=[.arith ltSymbol [x,y] true,.arith ltSymbol [x.succ,y.succ] false] := by
    simpa [ND.ltSuccReflect,ND.guardedArithmetic,StandardProof.atomicRoster] using hA
  subst A
  exact ltSuccReflectPRA history op x y

theorem eqSucc (hEq : ∀ x y,truth eqSymbol [x,y]=true ↔ x=y) (x y : NTerm) :
    PRAReady history op (ND.eqSucc (B:=B) eqSymbol hEq x y) := by
  intro A hA
  have he : A=[.arith eqSymbol [x.succ,y.succ] true,.arith eqSymbol [x,y] false] := by
    simpa [ND.eqSucc,ND.guardedArithmetic,StandardProof.atomicRoster] using hA
  subst A
  exact eqSuccPRA history op x y

theorem lookupEqIndex (parity : GraphParity truth) (hEq : ∀ x y,truth eqSymbol [x,y]=true ↔ x=y) (u j k x : NTerm) :
    PRAReady history op (ND.lookupEqIndex (B:=B) parity eqSymbol hEq u j k x) := by
  intro A hA
  have he : A=[graphAtom pathLookupPR [u,k] x,(graphAtom pathLookupPR [u,j] x).neg,.arith eqSymbol [j,k] false] := by
    simpa [ND.lookupEqIndex,ND.guardedArithmetic,StandardProof.atomicRoster] using hA
  subst A
  exact lookupEqIndexPRA history op u j k x

theorem lookupTransportIndex (parity : GraphParity truth) (hEq : ∀ x y,truth eqSymbol [x,y]=true ↔ x=y) (u j k z : NTerm) :
    PRAReady history op (ND.lookupTransportIndex (B:=B) parity eqSymbol hEq u j k z) := by
  intro A hA
  have he : A=[graphAtom pathLookupPR [u,k] z,(graphAtom pathLookupPR [u,j] z).neg,.arith eqSymbol [j,k] false] := by
    simpa [ND.lookupTransportIndex,ND.guardedArithmetic,StandardProof.atomicRoster] using hA
  subst A
  exact lookupEqIndexPRA history op u j k z

theorem lookupTransportTable (parity : GraphParity truth) (hEq : ∀ x y,truth eqSymbol [x,y]=true ↔ x=y) (x y j z : NTerm) :
    PRAReady history op (ND.lookupTransportTable (B:=B) parity eqSymbol hEq x y j z) := by
  intro A hA
  have he : A=[graphAtom pathLookupPR [y,j] z,(graphAtom pathLookupPR [x,j] z).neg,.arith eqSymbol [x,y] false] := by
    simpa [ND.lookupTransportTable,ND.guardedArithmetic,StandardProof.atomicRoster] using hA
  subst A
  exact lookupTransportTablePRA history op x y j z

theorem lookupExtendForward (parity : GraphParity truth) (hLt : ∀ x y,truth ltSymbol [x,y]=true ↔ x<y) (u a v n j z : NTerm) :
    PRAReady history op (ND.lookupExtendForward (B:=B) parity ltSymbol hLt u a v n j z) := by
  intro A hA
  have he : A=[graphAtom pathLookupPR [v,j] z,(graphAtom lengthPR [u] n).neg,(graphAtom pathExtendPR [u,a] v).neg,(graphAtom pathLookupPR [u,j] z).neg,.arith ltSymbol [j,n] false] := by
    simpa [ND.lookupExtendForward,ND.guardedArithmetic,StandardProof.atomicRoster] using hA
  subst A
  exact pathLookupForwardPRA history op u a v n j z

theorem pathLengthPos (hLt : ∀ x y,truth ltSymbol [x,y]=true ↔ x<y) (k : NTerm) :
    PRAReady history op (ND.pathLengthPos (B:=B) ltSymbol hLt k) := by
  intro A hA
  have he : A=[.arith ltSymbol [.num 0,k.succ] true] := by
    simpa [ND.pathLengthPos,ND.guardedArithmetic,StandardProof.atomicRoster] using hA
  subst A
  exact pathLengthPosPRA history op k

theorem pathLastLt (hLt : ∀ x y,truth ltSymbol [x,y]=true ↔ x<y) (k : NTerm) :
    PRAReady history op (ND.pathLastLt (B:=B) ltSymbol hLt k) := by
  intro A hA
  have he : A=[.arith ltSymbol [k,k.succ] true] := by
    simpa [ND.pathLastLt,ND.guardedArithmetic,StandardProof.atomicRoster] using hA
  subst A
  exact pathLastLtPRA history op k

theorem lessOneEqZero (hLt : ∀ x y,truth ltSymbol [x,y]=true ↔ x<y) (hEq : ∀ x y,truth eqSymbol [x,y]=true ↔ x=y) (j : NTerm) :
    PRAReady history op (ND.lessOneEqZero (B:=B) ltSymbol eqSymbol hLt hEq j) := by
  intro A hA
  have he : A=[.arith eqSymbol [j,.num 0] true,.arith ltSymbol [j,.num 1] false] := by
    simpa [ND.lessOneEqZero,ND.guardedArithmetic,StandardProof.atomicRoster] using hA
  subst A
  exact lessOneEqZeroPRA history op j

theorem ltOneZero (hLt : ∀ x y,truth ltSymbol [x,y]=true ↔ x<y) (hEq : ∀ x y,truth eqSymbol [x,y]=true ↔ x=y) (j : NTerm) :
    PRAReady history op (ND.ltOneZero (B:=B) ltSymbol eqSymbol hLt hEq j) := by
  intro A hA
  have he : A=[.arith eqSymbol [j,.num 0] true,.arith ltSymbol [j,.num 1] false] := by
    simpa [ND.ltOneZero,ND.guardedArithmetic,StandardProof.atomicRoster] using hA
  subst A
  exact lessOneEqZeroPRA history op j

theorem succNotLessOne (hLt : ∀ x y,truth ltSymbol [x,y]=true ↔ x<y) (j : NTerm) :
    PRAReady history op (ND.succNotLessOne (B:=B) ltSymbol hLt j) := by
  intro A hA
  have he : A=[.arith ltSymbol [j.succ,.num 1] false] := by
    simpa [ND.succNotLessOne,ND.guardedArithmetic,StandardProof.atomicRoster] using hA
  subst A
  exact succNotLessOnePRA history op j

theorem singletonInputTransport (parity : GraphParity truth) (hEq : ∀ x y,truth eqSymbol [x,y]=true ↔ x=y) (a b e : NTerm) :
    PRAReady history op (ND.singletonInputTransport (B:=B) parity eqSymbol hEq a b e) := by
  intro A hA
  have he : A=[graphAtom pathSingletonPR [b] e,(graphAtom pathSingletonPR [a] e).neg,.arith eqSymbol [a,b] false] := by
    simpa [ND.singletonInputTransport,ND.guardedArithmetic,StandardProof.atomicRoster] using hA
  subst A
  exact singletonInputTransportPRA history op a b e

theorem taskExEnvEq (parity : GraphParity truth) (hEq : ∀ x y,truth eqSymbol [x,y]=true ↔ x=y) (x a b e u v : NTerm) :
    PRAReady history op (ND.taskExEnvEq (B:=B) parity eqSymbol hEq x a b e u v) := by
  intro A hA
  have he : A=[.arith eqSymbol [u,v] true,.arith eqSymbol [x,a.succ] false,.arith eqSymbol [x,b.succ] false,(graphAtom envConsPR [a,e] u).neg,(graphAtom envConsPR [b,e] v).neg] := by
    simpa [ND.taskExEnvEq,ND.guardedArithmetic,StandardProof.atomicRoster] using hA
  subst A
  exact taskExEnvEqPRA history op x a b e u v

end PRAReady

#print axioms eqTransPRA
#print axioms taskExEnvEqPRA
end ParameterFreeReaders.Buchholz.ID.Candidates

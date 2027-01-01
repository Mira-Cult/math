import OrdinalAnalysisAdaptersBuchholzPi11Proof436.ReadyOracleTagged
set_option autoImplicit false
set_option maxHeartbeats 400000
set_option maxRecDepth 2048
namespace ParameterFreeReaders.Buchholz.ID.Candidates
open Aperture.Bridge Aperture.Code Aperture.PRA Aperture.PRA.Packed Aperture.PRA.ParameterFreePathModel
open PRSource
open _root_.ParameterFreeReaders.Buchholz.ID.ND (tableTagPR tableEnvPR tableKeyPR)
open scoped Aperture.PRA.Packed
theorem tableKeyM (history : PR 2) (p : PR 3) {M : Type} [Ops M] [Model M] (t e k : NTerm) (ν : Nat→M) :
    (praLiteral history p (graphAtom tableKeyPR [t,e] k)).holds ν ↔
      (praNTerm k).val ν=consN ((praNTerm t).val ν) ((praNTerm e).val ν) := by
  rw [graphAtomModel history p tableKeyPR [t,e] rfl k ν]
  rw [modelValuationCons,modelValuationCons,tableKeyPR,incE,pairE,Equations.proj,Equations.proj]
  rfl
theorem tableTagM (history : PR 2) (p : PR 3) {M : Type} [Ops M] [Model M] (k v : NTerm) (ν : Nat→M) :
    (praLiteral history p (graphAtom tableTagPR [k] v)).holds ν ↔ (praNTerm v).val ν=head ((praNTerm k).val ν) := by
  rw [graphAtomModel history p tableTagPR [k] rfl v ν,modelValuationCons,tableTagPR,headE,Equations.proj]
  rfl
theorem tableEnvM (history : PR 2) (p : PR 3) {M : Type} [Ops M] [Model M] (k v : NTerm) (ν : Nat→M) :
    (praLiteral history p (graphAtom tableEnvPR [k] v)).holds ν ↔ (praNTerm v).val ν=tail ((praNTerm k).val ν) := by
  rw [graphAtomModel history p tableEnvPR [k] rfl v ν,modelValuationCons,tableEnvPR,tailE,Equations.proj]
  rfl
theorem tableTagEqualityPRA (history : PR 2) (p : PR 3) (t e k u : NTerm) :
    ClauseProof history p [.arith eqSymbol [u,t] true,(graphAtom tableKeyPR [t,e] k).neg,(graphAtom tableTagPR [k] u).neg] := by
  apply arithmeticImpModel history p _ [graphAtom tableKeyPR [t,e] k,graphAtom tableTagPR [k] u] (by trivial) (by simp [graphAtom,Formula.arithmeticLiteral])
  intro M _ _ ν h
  have hk := (tableKeyM history p t e k ν).mp (h _ (by simp))
  have hu := (tableTagM history p k u ν).mp (h _ (by simp))
  apply (eqAtomModel history p u t ν).mpr
  rw [hu,hk,headCons]
theorem tableEnvEqualityPRA (history : PR 2) (p : PR 3) (t e k v : NTerm) :
    ClauseProof history p [.arith eqSymbol [v,e] true,(graphAtom tableKeyPR [t,e] k).neg,(graphAtom tableEnvPR [k] v).neg] := by
  apply arithmeticImpModel history p _ [graphAtom tableKeyPR [t,e] k,graphAtom tableEnvPR [k] v] (by trivial) (by simp [graphAtom,Formula.arithmeticLiteral])
  intro M _ _ ν h
  have hk := (tableKeyM history p t e k ν).mp (h _ (by simp))
  have hv := (tableEnvM history p k v ν).mp (h _ (by simp))
  apply (eqAtomModel history p v e ν).mpr
  rw [hv,hk,tailCons]
namespace PRAReady
variable {B : Bank}
theorem tableTagEquality (history : PR 2) (p : PR 3) (parity : GraphParity (runtimeTruth history p))
    (hEq : ∀ x y,runtimeTruth history p eqSymbol [x,y]=true ↔ x=y) (t e k u : NTerm) :
    PRAReady history p (_root_.ParameterFreeReaders.Buchholz.ID.ND.tableTagEquality (B:=B) parity eqSymbol hEq t e k u) := by
  intro A hA
  have he : A=[.arith eqSymbol [u,t] true,(graphAtom tableKeyPR [t,e] k).neg,(graphAtom tableTagPR [k] u).neg] := by
    simpa [_root_.ParameterFreeReaders.Buchholz.ID.ND.tableTagEquality,_root_.ParameterFreeReaders.Buchholz.ID.ND.decodedEquality,_root_.ParameterFreeReaders.Buchholz.ID.ND.guardedArithmetic,StandardProof.atomicRoster] using hA
  subst A; exact tableTagEqualityPRA _ _ _ _ _ _
theorem tableEnvEquality (history : PR 2) (p : PR 3) (parity : GraphParity (runtimeTruth history p))
    (hEq : ∀ x y,runtimeTruth history p eqSymbol [x,y]=true ↔ x=y) (t e k v : NTerm) :
    PRAReady history p (_root_.ParameterFreeReaders.Buchholz.ID.ND.tableEnvEquality (B:=B) parity eqSymbol hEq t e k v) := by
  intro A hA
  have he : A=[.arith eqSymbol [v,e] true,(graphAtom tableKeyPR [t,e] k).neg,(graphAtom tableEnvPR [k] v).neg] := by
    simpa [_root_.ParameterFreeReaders.Buchholz.ID.ND.tableEnvEquality,_root_.ParameterFreeReaders.Buchholz.ID.ND.decodedEquality,_root_.ParameterFreeReaders.Buchholz.ID.ND.guardedArithmetic,StandardProof.atomicRoster] using hA
  subst A; exact tableEnvEqualityPRA _ _ _ _ _ _
end PRAReady
#print axioms PRAReady.tableTagEquality
#print axioms PRAReady.tableEnvEquality
end ParameterFreeReaders.Buchholz.ID.Candidates

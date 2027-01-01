import OrdinalAnalysisAdaptersBuchholzPi11Proof436.PathMorePRA
import ParameterFreeReadersCoding.EnvironmentExtension
set_option autoImplicit false
namespace Aperture.PRA.ParameterFreePathModel
open Aperture.Bridge Aperture.Code Aperture.PRA Aperture.PRA.Packed Aperture.PRA.Packed.Rows
open ParameterFreeReaders.Numeric (field)
variable {M : Type} [Ops M] [Model M]
def modelNumeral : Nat→M
  | 0=>Z
  | n+1=>S (modelNumeral n)
theorem constantM {n : Nat} (k : Nat) (xs : Fin n→M) :
    eval (constant k) xs=modelNumeral k := by
  induction k with
  | zero=>exact Equations.zero xs
  | succ k ih=>unfold constant modelNumeral; rw [incE,ih]
theorem fieldM {n : Nat} (i : Nat) (f : PR n) (xs : Fin n→M) :
    eval (field i f) xs=slot (modelNumeral i) (eval f xs) := by
  unfold field slot drop run
  rw [headE,twoE,constantM]
end Aperture.PRA.ParameterFreePathModel

namespace ParameterFreeReaders.Buchholz.ID.Candidates
open Aperture.Bridge Aperture.Code Aperture.PRA Aperture.PRA.Packed Aperture.PRA.Packed.Rows Aperture.PRA.ParameterFreePathModel
open _root_.ParameterFreeReaders.Buchholz.ID.PRSource
attribute [local instance] Classical.propDecidable
theorem envConsGraphM (history : PR 2) (op : PR 3) {M : Type} [Ops M] [Model M] (a e e' : NTerm) (ν : Nat→M) :
    (praLiteral history op (graphAtom envConsPR [a,e] e')).holds ν ↔
      (praNTerm e').val ν=consN ((praNTerm a).val ν) ((praNTerm e).val ν) := by
  rw [graphAtomModel history op envConsPR [a,e] rfl e' ν]
  rw [modelValuationCons,modelValuationCons]
  unfold envConsPR
  rw [incE,pairE,Equations.proj,Equations.proj]
  rfl

theorem envLookupGraphM (history : PR 2) (op : PR 3) {M : Type} [Ops M] [Model M] (j : Nat) (e v : NTerm) (ν : Nat→M) :
    (praLiteral history op (graphAtom (lookupPR j) [e] v)).holds ν ↔
      (praNTerm v).val ν=slot (modelNumeral j) ((praNTerm e).val ν) := by
  rw [graphAtomModel history op (lookupPR j) [e] rfl v ν]
  unfold lookupPR
  rw [fieldM,Equations.proj,modelValuationCons]
  rfl

theorem consLookupZeroPRA (history : PR 2) (op : PR 3) (a e e' v : NTerm) :
    ClauseProof history op [.arith eqSymbol [a,v] true,
      (graphAtom (lookupPR 0) [e'] v).neg,(graphAtom envConsPR [a,e] e').neg] := by
  apply arithmeticImpModel history op _ [graphAtom (lookupPR 0) [e'] v,graphAtom envConsPR [a,e] e']
    (by trivial) (by simp [graphAtom,Formula.arithmeticLiteral])
  intro M _ _ ν h
  have hv:=(envLookupGraphM history op 0 e' v ν).mp (h _ List.mem_cons_self)
  have he:=(envConsGraphM history op a e e' ν).mp (h _ (by simp))
  apply (eqAtomModel history op a v ν).mpr
  rw [he,modelNumeral,slotZ] at hv
  exact hv.symm

theorem consLookupSuccPRA (history : PR 2) (op : PR 3) (j : Nat) (a e e' v : NTerm) :
    ClauseProof history op [graphAtom (lookupPR j) [e] v,
      (graphAtom (lookupPR (j+1)) [e'] v).neg,(graphAtom envConsPR [a,e] e').neg] := by
  apply arithmeticImpModel history op _ [graphAtom (lookupPR (j+1)) [e'] v,graphAtom envConsPR [a,e] e']
    (by trivial) (by simp [graphAtom,Formula.arithmeticLiteral])
  intro M _ _ ν h
  have hv:=(envLookupGraphM history op (j+1) e' v ν).mp (h _ List.mem_cons_self)
  have he:=(envConsGraphM history op a e e' ν).mp (h _ (by simp))
  apply (envLookupGraphM history op j e v ν).mpr
  rw [he,modelNumeral,slotS] at hv
  exact hv

namespace PRAReady
variable {B : Bank}
theorem consLookupZeroClause (history : PR 2) (op : PR 3) (a e e' v : NTerm) :
    PRAReady history op (Candidates.consLookupZeroClause (B:=B) history op a e e' v) := by
  intro A hA
  have he : A=[.arith eqSymbol [a,v] true,(graphAtom (lookupPR 0) [e'] v).neg,
      (graphAtom envConsPR [a,e] e').neg] := by simpa [Candidates.consLookupZeroClause,StandardProof.atomicRoster] using hA
  subst A
  exact consLookupZeroPRA history op a e e' v

theorem consLookupSuccClause (history : PR 2) (op : PR 3) (j : Nat) (a e e' v : NTerm) :
    PRAReady history op (Candidates.consLookupSuccClause (B:=B) history op j a e e' v) := by
  intro A hA
  have he : A=[graphAtom (lookupPR j) [e] v,(graphAtom (lookupPR (j+1)) [e'] v).neg,
      (graphAtom envConsPR [a,e] e').neg] := by simpa [Candidates.consLookupSuccClause,StandardProof.atomicRoster] using hA
  subst A
  exact consLookupSuccPRA history op j a e e' v
#print axioms consLookupSuccClause
end PRAReady
end ParameterFreeReaders.Buchholz.ID.Candidates

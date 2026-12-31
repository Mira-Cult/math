import ParameterFreeReadersCoding.RelativePathArithmetic
import ParameterFreeReadersCoding.RelativePathFormula
import ParameterFreeReadersCoding.PRGraphEquations
set_option autoImplicit false
set_option maxRecDepth 4096
namespace ParameterFreeReaders.Buchholz.ID.ND
open Aperture.Bridge Aperture.KB Aperture.Code
open ParameterFreeReaders.PackedWords (lengthPR)
open PRSource
open Candidates (Guard graphGuard)
open Candidates.ND (Derives)
variable {B : Bank} {truth : Nat→List Nat→Bool}

def pathLookupStepForward (parity : GraphParity truth) (lt : Nat) (hLt : ∀ x y,truth lt [x,y]=true ↔ x<y)
    (u x v n j y : NTerm) :
    StandardProof B truth [graphAtom pathLookupPR [v,j] y,(graphAtom lengthPR [u] n).neg,
      (graphAtom pathExtendPR [u,x] v).neg,(graphAtom pathLookupPR [u,j] y).neg,.arith lt [j,n] false] := by
  apply guardedArithmetic [graphGuard lengthPR [u] n,graphGuard pathExtendPR [u,x] v,graphGuard pathLookupPR [u,j] y,
    ⟨lt,[j,n],true⟩] (graphGuard pathLookupPR [v,j] y)
  intro env h
  have hn:=(pathLengthGuard parity u n env).mp (h _ List.mem_cons_self)
  have hv:=(pathExtendGuard parity u x v env).mp (h _ (List.mem_cons_of_mem _ List.mem_cons_self))
  have hy:=(pathLookupGuard parity u j y env).mp (h _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
  have hj : j.eval env<n.eval env := (hLt _ _).mp (h ⟨lt,[j,n],true⟩ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
  apply (pathLookupGuard parity v j y env).mpr
  rw [hv,pathExtendOldLookup _ _ _ (by rwa [←hn]),hy]

def pathLookupStepNew (parity : GraphParity truth) (u x v n : NTerm) :
    StandardProof B truth [graphAtom pathLookupPR [v,n] x,(graphAtom lengthPR [u] n).neg,
      (graphAtom pathExtendPR [u,x] v).neg] := by
  apply guardedArithmetic [graphGuard lengthPR [u] n,graphGuard pathExtendPR [u,x] v] (graphGuard pathLookupPR [v,n] x)
  intro env h
  have hn:=(pathLengthGuard parity u n env).mp (h _ List.mem_cons_self)
  have hv:=(pathExtendGuard parity u x v env).mp (h _ (List.mem_cons_of_mem _ List.mem_cons_self))
  apply (pathLookupGuard parity v n x env).mpr
  rw [hv,hn,pathExtendLastLookup]

def ltStepSplit (lt eq : Nat) (hLt : ∀ x y,truth lt [x,y]=true ↔ x<y)
    (hEq : ∀ x y,truth eq [x,y]=true ↔ x=y) (x y : NTerm) :
    StandardProof B truth [.disj (.arith lt [x,y] true) (.arith eq [x,y] true),.arith lt [x,y.succ] false] := by
  apply mergeDisj
  apply StandardProof.arithmeticClause
  · intro f hf; simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl|rfl|rfl <;> trivial
  · intro env
    by_cases h:x.eval env<y.eval env
    · exact ⟨lt,[x,y],true,by simp,(hLt _ _).mpr h⟩
    · by_cases h':x.eval env=y.eval env
      · exact ⟨eq,[x,y],true,by simp,(hEq _ _).mpr h'⟩
      · refine ⟨lt,[x,y.succ],false,by simp,?_⟩
        change truth lt [x.eval env,y.succ.eval env]=false
        cases ht:truth lt [x.eval env,y.succ.eval env]
        · rfl
        · have hs: x.eval env<y.succ.eval env := (hLt _ _).mp ht
          rw [NTerm.succ,NTerm.eval_add] at hs
          omega

def ltSuccDrop (lt : Nat) (hLt : ∀ x y,truth lt [x,y]=true ↔ x<y) (x y : NTerm) :
    StandardProof B truth [.arith lt [x,y] true,.arith lt [x.succ,y] false] := by
  apply guardedArithmetic [⟨lt,[x.succ,y],true⟩] ⟨lt,[x,y],true⟩
  intro env h
  have hs := (hLt _ _).mp (h _ List.mem_cons_self)
  change x.succ.eval env<y.eval env at hs
  rw [NTerm.succ,NTerm.eval_add] at hs
  exact (hLt _ _).mpr (by change x.eval env<y.eval env; omega)

def ltSuccReflect (lt : Nat) (hLt : ∀ x y,truth lt [x,y]=true ↔ x<y) (x y : NTerm) :
    StandardProof B truth [.arith lt [x,y] true,.arith lt [x.succ,y.succ] false] := by
  apply guardedArithmetic [⟨lt,[x.succ,y.succ],true⟩] ⟨lt,[x,y],true⟩
  intro env h
  have hs := (hLt _ _).mp (h _ List.mem_cons_self)
  change x.succ.eval env<y.succ.eval env at hs
  rw [NTerm.succ,NTerm.eval_add,NTerm.succ,NTerm.eval_add] at hs
  exact (hLt _ _).mpr (by change x.eval env<y.eval env; omega)

def eqSucc (eq : Nat) (hEq : ∀ x y,truth eq [x,y]=true ↔ x=y) (x y : NTerm) :
    StandardProof B truth [.arith eq [x.succ,y.succ] true,.arith eq [x,y] false] := by
  apply guardedArithmetic [⟨eq,[x,y],true⟩] ⟨eq,[x.succ,y.succ],true⟩
  intro env h
  have he := (hEq _ _).mp (h _ List.mem_cons_self)
  change x.eval env=y.eval env at he
  exact (hEq _ _).mpr (by change x.succ.eval env=y.succ.eval env; simp only [NTerm.succ,NTerm.eval_add,he])

def lookupEqIndex (parity : GraphParity truth) (eq : Nat) (hEq : ∀ x y,truth eq [x,y]=true ↔ x=y)
    (u j k x : NTerm) :
    StandardProof B truth [graphAtom pathLookupPR [u,k] x,(graphAtom pathLookupPR [u,j] x).neg,.arith eq [j,k] false] := by
  apply guardedArithmetic [graphGuard pathLookupPR [u,j] x,⟨eq,[j,k],true⟩] (graphGuard pathLookupPR [u,k] x)
  intro env h
  have hx:=(pathLookupGuard parity u j x env).mp (h _ List.mem_cons_self)
  have he : j.eval env=k.eval env := (hEq _ _).mp (h _ (List.mem_cons_of_mem _ List.mem_cons_self))
  exact (pathLookupGuard parity u k x env).mpr (by rwa [he] at hx)

#print axioms pathLookupStepForward
#print axioms pathLookupStepNew
#print axioms ltStepSplit
#print axioms lookupEqIndex
end ParameterFreeReaders.Buchholz.ID.ND

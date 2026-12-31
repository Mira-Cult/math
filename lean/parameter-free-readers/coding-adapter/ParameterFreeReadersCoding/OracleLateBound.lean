import ParameterFreeReadersCoding.OraclePrefixNonmember
set_option autoImplicit false
namespace ParameterFreeReaders.Buchholz.ID.ND
open Aperture.Bridge Aperture.Code
open PRSource (graphAtom)
open Candidates (graphGuard Guard)
variable {B : Bank} {truth : Nat→List Nat→Bool}

/-- A primitive-recursive bound on every key in a fixed finite
clause's key list. No search over computations or proofs. -/
def maxOn {n : Nat} : List (Fin n)→PR n
  | []=>.zero
  | i::is=>ltIf (maxOn is) (.proj i) (.proj i) (maxOn is)

theorem maxOnEval {n : Nat} (is : List (Fin n)) (σ : Fin n→Nat) (i : Fin n)
    (hi : i∈is) : σ i≤(maxOn is).eval σ := by
  induction is with
  | nil=>cases hi
  | cons j is ih=>
    simp only [maxOn,runLt,PR.eval]
    by_cases h : (maxOn is).eval σ < σ j
    · simp only [h,↓reduceIte]
      rcases List.mem_cons.mp hi with rfl|hm
      · exact Nat.le_refl _
      · exact Nat.le_trans (ih hm) (Nat.le_of_lt h)
    · simp only [h,↓reduceIte]
      rcases List.mem_cons.mp hi with rfl|hm
      · exact Nat.le_of_not_gt h
      · exact ih hm

def clauseBoundPR (n : Nat) : PR n := maxOn (List.finRange n)

theorem clauseBoundEval (n : Nat) (σ : Fin n→Nat) (i : Fin n) :
    σ i≤(clauseBoundPR n).eval σ := maxOnEval _ _ _ (by simp)

def clauseBoundGuard (parity : PRSource.GraphParity truth) (lt : Nat)
    (hLt : ∀ x y,truth lt [x,y]=true ↔ x<y)
    (keys : List NTerm) (k t : NTerm) (ht : t∈keys) :
    StandardProof B truth [.arith lt [t,k.succ] true,(graphAtom (clauseBoundPR keys.length) keys k).neg] := by
  apply guardedArithmetic [graphGuard (clauseBoundPR keys.length) keys k] ⟨lt,[t,k.succ],true⟩
  intro env h
  have hG:=h (graphGuard (clauseBoundPR keys.length) keys k) List.mem_cons_self
  change truth (PRSource.graphSymbol (clauseBoundPR keys.length)) (k.eval env::keys.map (NTerm.eval env))=true at hG
  have he:=(parity (clauseBoundPR keys.length) _ _ (by simp)).mp hG
  obtain ⟨i,hi⟩ := List.mem_iff_getElem.mp ht
  let idx : Fin keys.length := ⟨i,hi.1⟩
  have hle := clauseBoundEval keys.length (fun i=>(keys.map (NTerm.eval env))[i.val]?.getD 0) idx
  rw [←he] at hle
  have ht' : (keys.map (NTerm.eval env))[i]?.getD 0=t.eval env := by
    rw [List.getElem?_map,List.getElem?_eq_getElem hi.1,hi.2]
    rfl
  change (keys.map (NTerm.eval env))[i]?.getD 0≤k.eval env at hle
  rw [ht'] at hle
  apply (hLt _ _).mpr
  change t.eval env < k.succ.eval env
  rw [NTerm.succ,NTerm.eval_add]
  omega

#print axioms clauseBoundGuard
end ParameterFreeReaders.Buchholz.ID.ND

import ParameterFreeReadersCoding.RuntimeAtomPR
import ArithmeticCoding.ProgramDecode
set_option autoImplicit false
set_option linter.unusedSimpArgs false
namespace ParameterFreeReaders.Buchholz.ID.Candidates
open Aperture.Bridge Aperture.Code Aperture.KB ParameterFreeReaders.Numeric
open Aperture.Batch Aperture.Graded.PrimitiveDescent.Index
def graphPredicatePR (s : Nat) : (n : Nat) → PR n
  | 0 => .zero
  | n+1 =>
    let dec := Aperture.Batch.decode (s/2-1)
    if dec.1=n then
      match decodePR n dec.2 with
      | none => .zero
      | some p => eqBit (.proj 0) (.comp p (fun i=>.proj i.succ))
    else .zero

theorem graphPredicatePRExact (s : Nat) (xs : List Nat) :
    (graphPredicatePR s xs.length).eval (fun j=>xs[j.val]?.getD 0)=1 ↔
      PRSource.graphTruth s xs=true := by
  cases xs with
  | nil=>simp [graphPredicatePR,PRSource.graphTruth,PR.eval]
  | cons y xs=>
    simp only [List.length_cons, graphPredicatePR, PRSource.graphTruth]
    split
    next h =>
      split
      next heq => simp [PR.eval,heq]
      next p hp =>
        rw [eqBitExact]
        simp only [PR.eval, Fin.val_zero, List.getElem?_cons_zero, Option.getD_some,
          Fin.val_succ, List.getElem?_cons_succ, decide_eq_true_eq]
        simp [hp]
    next h=>simp [PR.eval]

#print axioms graphPredicatePRExact
end ParameterFreeReaders.Buchholz.ID.Candidates

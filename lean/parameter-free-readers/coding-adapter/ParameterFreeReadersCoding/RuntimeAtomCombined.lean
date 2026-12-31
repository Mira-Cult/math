import ParameterFreeReadersCoding.RuntimeAtomParity
import ParameterFreeReadersCoding.GraphAtomPR
set_option autoImplicit false
namespace ParameterFreeReaders.Buchholz.ID.Candidates
open Aperture.Bridge Aperture.Code Aperture.KB ParameterFreeReaders.Numeric

/-- A fixed arithmetic symbol and arity determine a concrete PR
program. Even graph identifiers are decoded at compilation time,
not by a universal evaluator inside the resulting PR expression. -/
def runtimePredicatePR (history : PR 2) (p : PR 3) (s n : Nat) : PR n :=
  if s=0 ∨ s%2=1 then runtimeExtraPR history p s n else graphPredicatePR s n

theorem runtimePredicatePRExact (history : PR 2) (p : PR 3) (s : Nat) (xs : List Nat) :
    (runtimePredicatePR history p s xs.length).eval (fun j=>xs[j.val]?.getD 0)=1 ↔
      runtimeTruth history p s xs=true := by
  unfold runtimePredicatePR runtimeTruth PRSource.combinedTruth
  split
  · exact runtimeExtraPRExact history p s xs
  · exact graphPredicatePRExact s xs

#print axioms runtimePredicatePRExact
end ParameterFreeReaders.Buchholz.ID.Candidates

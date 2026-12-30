import OriginalSeedRecoder.Transport.PortFill
import PrimitiveDescent.Internal.PRDescentReviewNativeCore

/-! Reindex the actual numerical checker on every input, not merely closed standard derivations. Arbitrary constant and syntax-computed grades, including the least finite grade, are treated identically. -/
namespace Aperture.PRA.Finite.Checker.Adapter
open Aperture.Bridge Aperture.Code Aperture.Graded.PrimitiveDescent
open DescentReview Printer
variable {M : Type} [Ops M] [Model M]

def entryAt (k : E) := pair k Walk.arg

theorem entryEval (k : E) (p : M) : at1 (entryAt k) p = pairN (at1 k p) p := by
  rw [at1,entryAt,pairE,Walk.arg,Equations.proj];rfl

theorem pairAccept (k : E) (s : Z3Source.Seq) (p : M) :
    at1 (Q.accepts k Walk.arg s) p = O ↔ at1 (Q.uniformFor s) (at1 (entryAt k) p) = O := by
  rw [entryEval,Q.uniformFor,at1,at1,seqAt,seqAt]
  simp only [pra_eval,fstPair,sndPair]
  rfl

theorem fixedAccept (s : Z3Source.Seq) (p : M) :
    at1 (Q.fixedFor s) p = O ↔ at1 (Q.uniformFor s) (pairN Z p) = O := by
  rw [Q.fixedFor,pairAccept,entryEval,show at1 Q.fail p = Z by rw [at1,Q.fail,constE];rfl]

theorem omegaAccept (s : Z3Source.Seq) (p : M) :
    at1 (Q.omegaFor s) p = O ↔
      at1 (Q.uniformFor s) (at1 Scan.inputAtMin p) = O :=
  pairAccept _ _ _

#print axioms fixedAccept
#print axioms omegaAccept
end Aperture.PRA.Finite.Checker.Adapter

import ArithmeticCodingMathlib.CanonicalEncoding
import ArithmeticCodingMathlib.LiteralPRSound
import PrimitiveDescent.Internal.PRDescentReviewChecker
import Mathlib.Computability.Primrec.List

/-! Canonical primitively codable instances for the existing Stock
source syntax, using the actual published numerical parser and
normalization programs. No second source encoding is introduced.
These are reusable for formal computability of source transformations. -/
namespace Aperture.ComputabilityBridge.CanonicalStockCoding
open Z3Source DescentReview
open Aperture.Bridge Aperture.Code
open Aperture.Graded.PrimitiveDescent.Walk

private theorem unaryCodePrim (p : PR 1) : Primrec (unary p) :=
  (unaryPrim p).of_eq fun n=>by
    unfold unary
    congr 1
    funext i
    exact Fin.cases rfl (fun j=>j.elim0) i

scoped instance numPrimcodable : Primcodable NumTm := canonicalPrimcodable num Read.readNum Read.readNum_ok
    (unary Q.normNum) (unaryCodePrim _) (fun n=>Q.normNum_ok n (n+1) (Nat.lt_succ_self _))
scoped instance termPrimcodable : Primcodable Tm := canonicalPrimcodable term Read.readTerm Read.readTerm_ok
    (unary (DescentReview.Q.normTerm arg)) (unaryCodePrim _) (fun n=>by rw [DescentReview.Q.normTerm_ok,argE])
scoped instance formPrimcodable : Primcodable Fm := canonicalPrimcodable form Read.readForm Read.readForm_ok
    (unary Q.normForm) (unaryCodePrim _) (fun n=>Q.normForm_ok n (n+1) (Nat.lt_succ_self _))
scoped instance seqPrimcodable : Primcodable Seq := canonicalPrimcodable sequent Read.readSeq Read.readSeq_ok
    (unary (DescentReview.Q.normSeq arg)) (unaryCodePrim _) (fun n=>by rw [DescentReview.Q.normSeq_ok,argE])
scoped instance proofPrimcodable : Primcodable Pf := canonicalPrimcodable proof (fun n=>Read.getPf (n+1) n)
    (fun p=>Read.pf_ok p _ (Nat.lt_succ_self _)) (unary Q.normProof) (unaryCodePrim _)
    (fun n=>Q.normProof_ok n (n+1) (Nat.lt_succ_self _))

open scoped Aperture.ComputabilityBridge.CanonicalStockCoding

theorem proofDecodeExact (n : Nat) : Encodable.decode (α:=Pf) n=Read.parse n := rfl

theorem proofCodeExact (p : Pf) : Encodable.encode p=proof p := rfl

#print axioms numPrimcodable
#print axioms termPrimcodable
#print axioms formPrimcodable
#print axioms seqPrimcodable
#print axioms proofPrimcodable
end Aperture.ComputabilityBridge.CanonicalStockCoding

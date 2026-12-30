import FiniteOrderCollapsing.FlatOriginalProofAdapter
import FiniteOrderCollapsing.Examples.OriginalProofAdapterTest
namespace FlatBH.OriginalProofTest
open FiniteTrace.OriginalProofAdapterTest (zeroCode zeroProof zeroInput)
open FlatBH.OriginalProofAdapter

theorem literalBound : proofBound? 2 zeroCode zeroProof = some (proofBound zeroInput) := accepted zeroInput
theorem zeroBoundLegal : valid 0 (proofBound zeroInput) = true := proofBoundLegal zeroInput
theorem gradeZeroMaster : validMaster (proofBound zeroInput) = true := (masterIff _).mpr ⟨0,zeroBoundLegal⟩
#eval (proofBound? 2 zeroCode zeroProof).map StagedBH.Term.stage
#eval (proofBound? 2 zeroCode zeroProof).map FlatBH.level
#eval (proofBound? 2 zeroCode zeroProof).map fun x => x.supports.length
theorem literalSyntaxBound : proofBoundSyntax? 2 zeroCode zeroProof = some (proofBoundSyntax zeroInput) := syntaxAccepted zeroInput
theorem literalSyntaxLegal : Surface.valid 0 (proofBoundSyntax zeroInput) = true := syntaxLegal zeroInput
#eval (proofBoundSyntax? 2 zeroCode zeroProof).map Surface.level
#print axioms literalSyntaxBound
#print axioms literalSyntaxLegal
#print axioms literalBound
#print axioms zeroBoundLegal
#print axioms gradeZeroMaster
end FlatBH.OriginalProofTest

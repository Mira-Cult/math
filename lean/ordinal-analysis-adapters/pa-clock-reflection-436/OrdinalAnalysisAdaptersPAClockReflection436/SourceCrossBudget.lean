import OrdinalAnalysisAdaptersPAClockReflection436.SourceSyntaxBudget
import OrdinalAnalysisAdaptersPAClockReflection436.MPSourceRank
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 5000000
set_option linter.unusedSimpArgs false
namespace PALogic.Spec.PA.Signed.Preproof
open Aperture.Bridge Aperture.Code Aperture.PRA Aperture.PRA.Packed
open Aperture.PRA.LiteralDiagonal.Model Aperture.PRA.LiteralDiagonal.StepDown
open Aperture.PRA.LiteralDiagonal.StepDown.SmallRank
open PALogic.Spec.PA.NumericSyntax.Model PALogic.Spec.PA.Certificate.NumericalCheck.Model
open scoped Aperture.PRA.Packed
variable {M:Type}[Ops M][Model M]

/-- A fixed source budget computed from the unannotated original
proof-tree code. Its value is independent of numeral substitution
and of all later branch choices. -/
def syntaxBudget (d:M):M:=S (S ((S d⊕ₚS d)⊕ₚ(S d⊕ₚS d)))
def syntaxBudgetPR {k:Nat}(d:PR k):PR k :=
  let t:=add (inc d) (inc d)
  inc (inc (add t t))
def crossBudget (d:M):M:=S (triple (syntaxBudget d))
def crossBudgetPR {k:Nat}(d:PR k):PR k:=inc (triplePR (syntaxBudgetPR d))

theorem syntaxBudgetExact {k:Nat}(d:PR k)(v:Fin k→M):
    eval (syntaxBudgetPR d) v=syntaxBudget (eval d v) := by
  unfold syntaxBudget syntaxBudgetPR
  simp only [incE,addE]
theorem crossBudgetExact {k:Nat}(d:PR k)(v:Fin k→M):
    eval (crossBudgetPR d) v=crossBudget (eval d v) := by
  unfold crossBudget crossBudgetPR
  rw [incE,tripleExact,syntaxBudgetExact]

theorem mpConjBudget (s d:M)(h:VProof (MP.proofM s) (MP.formM s))
    (tag:F (G (MP.proofM s))=Z)(bound:G (MP.proofM s)≤ₚd):
    MP.conjCount s≤ₚsyntaxBudget d := by
  have facts:=acceptedMPMachine _ _ h tag
  dsimp only at facts
  have l:=sourceFieldLogicalBound 0 (MP.proofM s) facts.1
  have r:=sourceFieldLogicalBound 1 (MP.proofM s) facts.2.1
  have l' :at1 logicalSizePR (MP.pRaw s)≤ₚS d:=by
    rw [MP.pRawExact];exact leTrans l (leSucc bound)
  have r' :at1 logicalSizePR (MP.qRaw s)≤ₚS d:=by
    rw [MP.qRawExact];exact leTrans r (leSucc bound)
  have e:=leTrans (leAddRight l' _) (leAddLeft _ r')
  unfold MP.conjCount MP.twice syntaxBudget
  exact leSucc (leSucc (leTrans (leAddRight e _) (leAddLeft _ e)))

theorem mpScaledConjBudget (s d c:M)(h:VProof (MP.proofM s) (MP.formM s))
    (tag:F (G (MP.proofM s))=Z)(bound:G (MP.proofM s)≤ₚd)
    (actual:crossBudget d≤ₚc):triple (MP.conjCount s)≤ₚc := by
  have e:=tripleMono (mpConjBudget s d h tag bound)
  exact leTrans (leTrans e (leStep _)) actual

theorem mpScaledConjBudgetSplit (s d c:M)(h:VProof (MP.proofM s) (MP.formM s))
    (tag:F (G (MP.proofM s))=Z)(bound:G (MP.proofM s)≤ₚd)
    (actual:crossBudget d≤ₚc):S (triple (MP.conjCount s))≤ₚc :=
  leTrans (leSucc (tripleMono (mpConjBudget s d h tag bound))) actual

#print axioms mpConjBudget
#print axioms mpScaledConjBudget
#print axioms mpScaledConjBudgetSplit
end PALogic.Spec.PA.Signed.Preproof

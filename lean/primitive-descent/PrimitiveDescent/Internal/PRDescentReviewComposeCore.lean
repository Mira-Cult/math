import PrimitiveDescent.Internal.PRDescentReviewRead
import PrimitiveDescent.Internal.PRDescentReviewContradiction
import PrimitiveDescent.Internal.PRDescentReviewMin
import PrimitiveDescent.Internal.PRDescentReviewGrade
import PrimitiveDescent.Internal.PRDescentReviewCmp
import PrimitiveDescent.Internal.PRDescentSeedDefs

/-! The only extra hypothesis in the numerical endpoint is the compiler
    equation. The ungraded union starts at a grade obtained without a
    witness search. The checker and extraction are separate. -/
namespace DescentReview
open Z3Source Aperture.Bridge Aperture.Batch Aperture.Graded Aperture.Graded.PrimitiveDescent
open Aperture.Code (E unary pair one left right runOne)
open Walk (proof input)
open Encoded (fixed allGrades compose)

def Builds (b : E) : Prop :=
  ∀ (g : Nat) (p : Pf), infer (Ctx.empty (g+2)) p = some ⟨[],[]⟩ →
    unary b (input g p) = Syntax.startSeed g p

def erase01 (x : E) := pair (left x) (push01 (right x))

theorem erase01_ok (g : Nat) (p : Pf) :
    unary (erase01 (.proj 0)) (input g p) = input g (close01 p) := by
  have h : unary (right (.proj 0)) (input g p) = proof p := by
    simp only [input,clock_code]
  rw [erase01,Aperture.Code.pairEq,push01_ok h]
  simp only [input,clock_code]

def runAt (b : E) := one b (erase01 (.proj 0))
def plain (b : E) := one (runAt b) pairGrade

theorem compiledAt (b : E) (ok : Builds b)
    (e : infer (Ctx.empty (g+2)) p = some ⟨[],[zo]⟩) :
    unary (runAt b) (input g p) = Syntax.startSeed g (close01 p) := by
  rw [runAt,show unary (one b (erase01 (.proj 0))) (input g p) =
      unary b (unary (erase01 (.proj 0)) (input g p)) from runOne _ _ _,
    erase01_ok,ok _ _ (close01_ok e)]

def fixed01 (b : E) := compose fixed (runAt b)
def limit01 (b : E) := compose allGrades (runAt b)
def omega01 (b : E) := compose allGrades (plain b)

def checkOmega (x : Nat) := (Read.parse x).bind Support.inferOmega

theorem omega_ok (x : Nat) (s : Seq) :
    checkOmega x = some s ↔ ∃ p, proof p = x ∧ ∃ k, infer (Ctx.empty k) p = some s := by
  simp only [checkOmega,Option.bind_eq_some_iff,Read.parse_ok,Support.finiteSupport]

end DescentReview

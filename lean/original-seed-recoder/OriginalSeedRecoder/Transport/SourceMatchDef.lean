import OriginalSeedRecoder.Transport.ModelQuotePlan
import OriginalSeedRecoder.Transport.SourceScanDef
import OriginalSeedRecoder.Transport.ReviewProofInd

/-! The checker's sequent and the emitted pair of descriptor streams.
    The test is quantifier-free in the language with PR function symbols. -/
namespace Aperture.PRA.Finite.Expr.Plain
open Bridge Code Rows
open Aperture.PRA.Finite.Printer
open Exec (eqv eqvLit litEq Select eqvHit eqvMiss)
open BoolCode (both either)
variable {M : Type} [Ops M] [Model M]


open Checker (infer L R output)

def Match (c p : M) :=
  prior p = mapped (L (infer c p)) ∧ post p = mapped (R (infer c p))

theorem matchOutput {c p l r : M} (h : pairN l r = P (infer c p)) :
    Match c p ↔ prior p = mapped l ∧ post p = mapped r := by
  rw [Match,L,R,←h,fstPair,sndPair]

declare_model_quote qSourceinfer for infer [c, p] unfolding [infer, visit, result]


def matchTest : Test (M:=M) fun u => Match (F (G u)) (F u) :=
  (Test.and
    ⟨BoolCode.test (prior (F sym)) (mapped (L (infer (F (G sym)) (F sym)))),by
      intro u;simp only [L,omega_quote,BoolCode.test_iff]⟩
    ⟨BoolCode.test (post (F sym)) (mapped (R (infer (F (G sym)) (F sym)))),by
      intro u;simp only [R,omega_quote,BoolCode.test_iff]⟩)

theorem beforeEq {p m x y : M} (h : rowN p = state m x y) : prior p = x := by
  rw [prior,h,state,sndPair,fstPair]
theorem afterEq {p m x y : M} (h : rowN p = state m x y) : post p = y := by
  rw [post,h,state,sndPair,sndPair]
theorem costEq {p m x y : M} (h : rowN p = state m x y) : costN p = m := by
  rw [costN,h,state,fstPair]

#print axioms matchTest
end Aperture.PRA.Finite.Expr.Plain

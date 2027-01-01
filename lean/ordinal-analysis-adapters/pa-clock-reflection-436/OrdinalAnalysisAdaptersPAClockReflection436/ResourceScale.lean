import OrdinalAnalysisAdaptersPAClockReflection436.SmallRankSplit
import OrdinalAnalysisAdaptersPAClockReflection436.PreproofGuard
import OrdinalAnalysisAdaptersGoodsteinMathlib436.NativeGoodsteinProduct
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3000000
namespace PALogic.Spec.PA.Signed.Preproof
open Aperture.Bridge Aperture.Code Aperture.PRA Aperture.PRA.Packed
open Aperture.PRA.LiteralDiagonal.StepDown.SmallRank
open OrdinalProperties.Goodstein.Coded OrdinalProperties.Goodstein.Model
open L2Logic.CodedOmega.Literal.L2Transfer.ArithLaws
open scoped Aperture.PRA.Packed
variable {M:Type}[Ops M][Model M]
attribute [local instance] Classical.propDecidable

def pow3 (n:M):M:=at1 power3PR n
theorem pow3Zero :pow3 (Z:M)=O := by
  unfold pow3 power3PR at1
  rw [Equations.recZ,constE];rfl

theorem timesThree (n:M):timesM (lit 3) n=triple n := by
  unfold triple
  change timesM (S (S (S Z))) n=_
  rw [timesMSucc,timesMSucc,timesMSucc,timesMZero,addZero]

theorem pow3Succ (n:M):pow3 (S n)=triple (pow3 n) := by
  unfold pow3 power3PR at1
  rw [Equations.recS,twoE,constE,Equations.proj]
  change timesM (lit 3:M) (pow3 n)=triple (pow3 n)
  exact timesThree _

/-- The exact acc1 guard can pay the scaled finite coefficient of any
given source state whose unscaled count is bounded by the source's
actual resource index. -/
theorem pow3Lower (n:M):S n≤ₚpow3 n := by
  apply Model.induction (fun n=>S n≤ₚpow3 n)
    (by unfold pow3; pra_matrix)
  · rw [pow3Zero];exact leR _
  · intro n ih
    rw [pow3Succ]
    apply leTrans ?_ (tripleMono ih)
    rw [tripleSucc]
    apply leSucc
    apply leSucc
    exact leTrans (leTrans (leParts n n) (leParts (n⊕ₚn) n)) (leStep _)

theorem pow3Resource (n:M):S (triple n)≤ₚpow3 (S n) := by
  rw [pow3Succ]
  apply leTrans ?_ (tripleMono (pow3Lower n))
  rw [tripleSucc]
  exact leTrans (leStep _) (leStep _)

theorem scaledResource (v k c:M)(h:v≤ₚk)(hc:pow3 (S k)≤ₚc):S (triple v)≤ₚc :=
  leTrans (leSucc (tripleMono h)) (leTrans (pow3Resource k) hc)

#print axioms scaledResource
end PALogic.Spec.PA.Signed.Preproof

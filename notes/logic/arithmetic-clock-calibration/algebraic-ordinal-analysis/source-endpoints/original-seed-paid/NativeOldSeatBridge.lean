import OriginalSeedRecoder.Arithmetic.PRANative
import OriginalSeedRecoder.Transport.NativeComplete
import PRALogic.Completeness

namespace Aegis.NativeOldSeatBridge
open Aperture.Bridge Aperture.Code
open Aperture.PRA Aperture.PRA.Object
open Aperture.Graded.PrimitiveDescent.Encoded
open DescentReview.Native (falseSeq)
open Aperture.PRA.Finite.Expr.Native (checkedMatrix pair01By readBoth)
variable {M : Type} [Ops M] [Model M]

/-- Exact historical NativePRAbortSourceCertificates.sourceGraphSeatPR. -/
def sourceGraphSeatPR (launch : PR 1) : PR 2 :=
  two allGrades (.proj 1) (one launch (.proj 0))

/-- Exact historical NativePRAbortGraphAdmission.oldGraphDescentFormula. -/
def oldGraphDescentFormula (check launch : PR 1) : Fm :=
  .imp (.eq (.one check (.var 0)) (.succ .zero))
    (.eq (.two Aperture.Graded.Wide.literal
      (.two (sourceGraphSeatPR launch) (.var 0) (.succ (.var 1)))
      (.two (sourceGraphSeatPR launch) (.var 0) (.var 1))) (.succ .zero))

def launchFor (input : PR 1) : PR 1 := one DescentReview.Raw.run01 input
def chainFor (input : PR 1) : PR 2 :=
  two DescentReview.Raw.wide01 (.proj 1) (one input (.proj 0))

theorem chainAt (input : PR 1) (p n : M) :
    at2 (chainFor input) p n = at2 DescentReview.Raw.wide01 n (at1 input p) := by
  unfold at2 chainFor
  rw [twoE,oneE,Equations.proj,Equations.proj]
  rfl

theorem exactSeat (input : PR 1) (p n : M) :
    at2 (chainFor input) p n = at2 (sourceGraphSeatPR (launchFor input)) p n := by
  rw [chainAt,DescentReview.Raw.wide01,composed]
  unfold at2 sourceGraphSeatPR
  rw [twoE,Equations.proj,oneE,Equations.proj]
  change at2 allGrades n (at1 DescentReview.Raw.run01 (at1 input p)) =
    at2 allGrades n (at1 (launchFor input) p)
  have h : at1 (launchFor input) p = at1 DescentReview.Raw.run01 (at1 input p) := oneE ..
  rw [h]

/-- Native stage-first derivation applied to the exact graph seat, not an
    independent guessed ordinal or a witness search. -/
theorem stepModel (check input : PR 1) (p n : M)
    (ok : at1 check p = O)
    (admit : at1 check p = O →
      at1 (DescentReview.Q.uniformFor falseSeq) (at1 input p) = O) :
    at2 Aperture.Graded.Wide.literal
      (at2 (sourceGraphSeatPR (launchFor input)) p (S n))
      (at2 (sourceGraphSeatPR (launchFor input)) p n)=O := by
  let ν := extend (at1 input p) (extend n (fun _=>Z))
  have z := sound (pair01By checkedMatrix) (M:=M)
    (fun _ a=>False.elim a) ν (by intro q h; cases h)
  have v := (readBoth _ _ _ _ ν).mp z (admit ok)
  rw [← exactSeat,← exactSeat,chainAt,chainAt]
  exact v.2

/-- Original-source admission alone is needed. This is a proof in
    arbitrary PRA models; no well-foundedness premise. -/
theorem oldGraphDescentFromIngress (check input : PR 1)
    (admit : ∀ {N : Type} [Ops N] [Model N] (p : N), at1 check p=O →
      at1 (DescentReview.Q.uniformFor falseSeq) (at1 input p)=O) :
    Derives plain [] (oldGraphDescentFormula check (launchFor input)) := by
  apply complete
  intro N o m a ν h
  simp only [oldGraphDescentFormula,Fm.holds,Tm.valOne,Tm.valTwo,Tm.valSucc,Tm.valZero,Tm.val]
  intro ok
  exact stepModel check input (ν 0) (ν 1) ok (admit _)

/-- Unconditional native bare 0=1 acceptance version, independent of
    the older tagged-debt recoder. -/
theorem nativeDescent :
    Derives plain [] (oldGraphDescentFormula (DescentReview.Q.uniformFor falseSeq)
      (launchFor (.proj 0))) := by
  apply oldGraphDescentFromIngress
  intro N o m p ok
  unfold at1 at *
  rw [Equations.proj]
  exact ok

#print axioms exactSeat
#print axioms stepModel
#print axioms oldGraphDescentFromIngress
#print axioms nativeDescent
end Aegis.NativeOldSeatBridge

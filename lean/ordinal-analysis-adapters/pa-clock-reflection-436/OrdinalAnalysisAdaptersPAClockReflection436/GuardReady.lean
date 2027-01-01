import OrdinalAnalysisAdaptersPAClockReflection436.ResourceBase
import OrdinalAnalysisAdaptersPAClockReflection436.ResourceBranch
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 5000000
set_option linter.unusedSimpArgs false
namespace PALogic.Spec.PA.Signed.Preproof
open Aperture.Bridge Aperture.Code Aperture.PRA Aperture.PRA.Packed
open Aperture.PRA.LiteralDiagonal.Model PALogic.Spec.PA.Signed
open scoped Aperture.PRA.Packed
variable {M:Type}[Ops M][Model M]
attribute [local instance] Classical.propDecidable

theorem indexBelowPower (i:M):i≤ₚpower3 (S i) :=
  leTrans (leStep _) (leTrans (leStep _) (power3Growth _))
theorem guardBaseMono (w w' a a':M)(hr:resourceBound w≤ₚresourceBound w')(ha:a≤ₚa'):
    guardBase w a≤ₚguardBase w' a' := by
  rw [guardBaseExact,guardBaseExact]
  by_cases z:a'=Z
  · have e:a=Z:=by rw [z] at ha;unfold LEq at ha;rw [subZ] at ha;exact ha
    rw [ite_eq_left e,ite_eq_left z];exact hr
  · rw [ite_eq_right z]
    by_cases e:a=Z
    · rw [ite_eq_left e];exact leTrans hr (indexBelowPower _)
    · rw [ite_eq_right e];exact power3Mono _ _ (leSucc hr)

noncomputable def indexGuard (i a:M):M:=if a=Z then i else power3 (S i)
def indexGuardPR :PR 2:=chooseZero (.proj 1) (.proj 0) (one power3PR (inc (.proj 0)))
theorem indexGuardExact (i a:M):at2 indexGuardPR i a=indexGuard i a := by
  unfold indexGuardPR at2 indexGuard
  simp only [chooseE,oneE,incE,Equations.proj]
  change cond a i (power3 (S i))=_
  by_cases z:a=Z
  · rw [z,condZ,ite_eq_left rfl]
  · rw [condNZ z,ite_eq_right z]
/-- State-dependent ready condition. Adding an absence index i is
safe at a fixed numerical value c exactly when the chosen index's
own guard is already below c. The result extends to the later
strictly larger value reached by the literal paid stack step. -/
theorem guardBaseUnderIndex (w child i a a' c:M)
    (hr:resourceBound child≤ₚnormMax i (resourceBound w))(ha:a'≤ₚa)
    (hw:guardBase w a≤ₚc)(hi:indexGuard i a≤ₚc):
    guardBase child a'≤ₚc := by
  rw [guardBaseExact] at hw ⊢
  unfold indexGuard at hi
  by_cases z:a=Z
  · have e:a'=Z:=by rw [z] at ha;unfold LEq at ha;rw [subZ] at ha;exact ha
    rw [ite_eq_left z] at hw hi
    rw [ite_eq_left e]
    exact leTrans hr ((normMaxLe _ _ _).mpr ⟨hi,hw⟩)
  · rw [ite_eq_right z] at hw hi
    have power:power3 (S (resourceBound child))≤ₚc:=by
      have h:=power3Mono _ _ (leSucc hr)
      unfold normMax at h
      by_cases lr:i<ₚresourceBound w
      · rw [ite_eq_left lr] at h;exact leTrans h hw
      · rw [ite_eq_right lr] at h;exact leTrans h hi
    by_cases e:a'=Z
    · rw [ite_eq_left e]
      exact leTrans (indexBelowPower _) power
    · rw [ite_eq_right e];exact power

theorem readyOrdinary (w child b a a' c:M)(h:unaryIntro b w child)(hn:F b≠lit 3)
    (ha:a'≤ₚa)(ready:guardBase w a≤ₚc):guardBase child a'≤ₚc :=
  leTrans (guardBaseMono _ _ _ _ (resourceOrdinaryBranch _ _ _ hn h) ha) ready

theorem readyUniversal (w child b i a a' c:M)
    (h:subSeq child (consN (pairN (lit 3) i) (consN b w)))(hn:F b≠lit 3)
    (ha:a'≤ₚa)(ready:guardBase w a≤ₚc)(selected:at2 indexGuardPR i a≤ₚc):
    guardBase child a'≤ₚc := by
  rw [indexGuardExact] at selected
  exact guardBaseUnderIndex _ _ _ _ _ _ (resourceUniversalBranch _ _ _ _ hn h) ha ready selected

theorem readyResource (w child i a a' c:M)
    (h:unaryIntro (pairN (lit 3) i) w child)
    (ha:a'≤ₚa)(ready:guardBase w a≤ₚc)(selected:at2 indexGuardPR i a≤ₚc):
    guardBase child a'≤ₚc := by
  rw [indexGuardExact] at selected
  exact guardBaseUnderIndex _ _ _ _ _ _ (resourceAbsenceBranch _ _ _ h) ha ready selected

#print axioms guardBaseMono
#print axioms guardBaseUnderIndex
#print axioms readyOrdinary
#print axioms readyUniversal
#print axioms readyResource
end PALogic.Spec.PA.Signed.Preproof

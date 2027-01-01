import OrdinalAnalysisAdaptersPAClockReflection436.HardyZeroOmegaGrowth
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 7000000
namespace Aperture.PRA.LiteralDiagonal.StepDown.Dynamic
open Aperture.Bridge Aperture.Code Aperture.PRA Aperture.PRA.Packed
open Aperture.PRA.Packed.Rows Aperture.PRA.Packed.Course
open Aperture.PRA.LiteralDiagonal.Model
open PALogic.Spec.PA.Certificate.NumericalCheck.Model
open BeeperPA.Ordinal.Coding.Model OrdinalProperties.Goodstein.Model
open scoped Aperture.PRA.Packed
variable {M:Type} [Ops M] [Model M]
attribute [local instance] Classical.propDecidable

theorem pow3Zero:pow3 (Z:M)=O:=by unfold pow3 PALogic.Spec.PA.Signed.Preproof.power3PR at1;rw [Equations.recZ,constE];rfl
theorem pow3Succ (j:M):pow3 (S j)=pow3 j⊕ₚpow3 j⊕ₚpow3 j:=by
  unfold pow3
  change eval PALogic.Spec.PA.Signed.Preproof.power3PR (push (S j) Fin.elim0)=_
  unfold PALogic.Spec.PA.Signed.Preproof.power3PR
  rw [Equations.recS,twoE,constE,Equations.proj]
  change at2 PALogic.Spec.PA.NumericSyntax.mulPR (lit 3) (pow3 j)=_
  change at2 PALogic.Spec.PA.NumericSyntax.mulPR (S (S (S Z))) (pow3 j)=_
  rw [modelMulLeftSucc,modelMulLeftSucc,modelMulLeftSucc,modelMulLeftZero,addZero]
  rfl

theorem doubleMono (a b:M)(h:a≤ₚb):a⊕ₚa≤ₚb⊕ₚb:=leTrans (leAddRight h _) (leAddLeft _ h)
theorem tripleMono (a b:M)(h:a≤ₚb):a⊕ₚa⊕ₚa≤ₚb⊕ₚb⊕ₚb:=leTrans (leAddRight (doubleMono a b h) _) (leAddLeft _ h)
theorem doubleSucc (x:M):S x⊕ₚS x=S (S (x⊕ₚx)):=by rw [addS,addSucc]

theorem pow3Ge (j:M):S j≤ₚpow3 j:=by
  apply Model.induction (fun j:M=>S j≤ₚpow3 j) (by unfold LEq pow3;pra_matrix)
  · rw [pow3Zero];exact leR _
  · intro j ih;rw [pow3Succ]
    have one:O≤ₚpow3 j:=leTrans (leSucc (leZ _)) ih
    have step:S (pow3 j)≤ₚpow3 j⊕ₚpow3 j:=by
      have h:=leAddLeft (pow3 j) one
      change pow3 j ⊕ₚ S Z≤ₚpow3 j⊕ₚpow3 j at h
      rwa [addS,addZ] at h
    exact leTrans (leSucc ih) (leTrans step (leParts _ _))

theorem pow3Mono (a b:M)(h:a≤ₚb):pow3 a≤ₚpow3 b:=by
  have step:∀ j:M,pow3 a≤ₚpow3 (a⊕ₚj):=by
    apply Model.induction (fun j:M=>pow3 a≤ₚpow3 (a⊕ₚj)) (by unfold LEq pow3;pra_matrix)
    · rw [addZ];exact leR _
    · intro j ih;rw [addS,pow3Succ];exact leTrans ih (leTrans (leParts _ _) (leParts _ _))
  have q:=step (b⊖ₚa);rwa [invSub _ _ h] at q

/-- Each pair of paid omega components multiplies the accumulated value by
at least three. This is proved on actual terminating prefixes, not inferred
from ordinal inequality. -/
theorem omegaPairsValue (t m c:M)(hc:O≤ₚc)(term:F (runState t (omegaRun (m⊕ₚm) c))=Z):
    pow3 m≤ₚG (runState t (omegaRun (m⊕ₚm) c)):=by
  have all:∀ j:M,j≤ₚm→pow3 j≤ₚG (runState t (omegaRun (j⊕ₚj) c)):=by
    apply Model.induction (fun j:M=>j≤ₚm→pow3 j≤ₚG (runState t (omegaRun (j⊕ₚj) c))) (by unfold LEq pow3 runState;pra_matrix)
    · intro _;rw [pow3Zero,addZ];exact leTrans hc (omegaPrefixGe _ _ _ _ term (leZ _))
    · intro j ih hj
      have hj':j≤ₚm:=leTrans (leStep j) hj
      have h2:S (S (j⊕ₚj))≤ₚm⊕ₚm:=by rw [←doubleSucc];exact doubleMono _ _ hj
      have h1:j⊕ₚj<ₚm⊕ₚm:=leTrans (leStep _) h2
      have hstep1:=omegaPrefixStep t (m⊕ₚm) c (j⊕ₚj) term h1
      have hstep2:=omegaPrefixStep t (m⊕ₚm) c (S (j⊕ₚj)) term h2
      rw [pow3Succ,doubleSucc,hstep2,hstep1]
      let v:=G (runState t (omegaRun (j⊕ₚj) c))
      have ge:=ih hj'
      change pow3 j⊕ₚpow3 j⊕ₚpow3 j≤ₚ(v⊕ₚS v)⊕ₚS (v⊕ₚS v)
      have hA:v⊕ₚv≤ₚv⊕ₚS v:=leAddLeft _ (leStep _)
      have hB:v≤ₚS (v⊕ₚS v):=leTrans (leParts _ _) (leStep _)
      exact leTrans (tripleMono _ _ ge) (leTrans (leAddRight hA _) (leAddLeft _ hB))
  exact all m (leR _)

#print axioms omegaPairsValue
#print axioms pow3Mono
#print axioms pow3Ge
end Aperture.PRA.LiteralDiagonal.StepDown.Dynamic

import OrdinalAnalysisAdaptersPAClockReflection436.PreproofGuard
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 5000000
set_option linter.unusedSimpArgs false
namespace PALogic.Spec.PA.Signed.Preproof
open Aperture.Bridge Aperture.Code Aperture.PRA Aperture.PRA.Packed
open PALogic.Spec.PA.NumericSyntax PALogic.Spec.PA.Certificate.NumericalCheck
open PALogic.Spec.PA.Signed
open scoped Aperture.PRA.Packed
variable {M:Type}[Ops M][Model M]
attribute [local instance] Classical.propDecidable

def power3 (n:M):M:=at1 power3PR n
theorem power3Zero : power3 (Z:M)=O := by
  unfold power3 at1 power3PR
  rw [Equations.recZ,constE]
  rfl
theorem tripleMul (a:M):at2 mulPR (lit 3) a=(a⊕ₚa)⊕ₚa := by
  unfold at2 mulPR
  change eval (.recN .zero (add (.proj 0) (.proj 2))) (push (S (S (S Z))) (push a Fin.elim0))=_
  simp only [Equations.recS,Equations.recZ,Equations.zero,addE,Equations.proj]
  change ((Z⊕ₚa)⊕ₚa)⊕ₚa=_
  rw [addZero]
theorem power3Succ (n:M):power3 (S n)=(power3 n⊕ₚpower3 n)⊕ₚpower3 n := by
  unfold power3 at1 power3PR
  rw [Equations.recS,twoE,constE,Equations.proj]
  change at2 mulPR (lit 3) (power3 n)=_
  exact tripleMul _
theorem power3Step (n:M):power3 n≤ₚpower3 (S n) := by
  rw [power3Succ]
  exact leTrans (leParts _ _) (leParts _ _)
theorem power3Growth (n:M):S n≤ₚpower3 n := by
  refine Model.induction (fun i=>S i≤ₚpower3 i) (by unfold power3 LEq;pra_matrix) ?_ ?_ n
  · rw [power3Zero];exact leR _
  · intro i ih
    have hO:O≤ₚpower3 i:=leTrans (leSucc (leZ _)) ih
    rw [power3Succ]
    have p:S (power3 i)≤ₚpower3 i⊕ₚpower3 i:=by
      have h:=leAddLeft (power3 i) hO
      change power3 i⊕ₚS Z≤ₚpower3 i⊕ₚpower3 i at h
      rw [addS,addZ] at h
      exact h
    exact leTrans (leSucc ih) (leTrans p (leParts _ _))
theorem power3Mono (a b:M)(h:a≤ₚb):power3 a≤ₚpower3 b := by
  have aux:∀ n:M,power3 a≤ₚpower3 (a⊕ₚn):=by
    apply Model.induction (fun n=>power3 a≤ₚpower3 (a⊕ₚn)) (by unfold LEq power3;pra_matrix)
    · rw [addZ];exact leR _
    · intro n ih
      rw [addS]
      exact leTrans ih (power3Step _)
  rw [←invSub _ _ h]
  exact aux _
def guardBase (w a:M):M:=at2 (guardParam (.proj 0) (.proj 1)) w a
theorem guardBaseExact (w a:M):guardBase w a=if a=Z then resourceBound w else power3 (S (resourceBound w)) := by
  unfold guardBase guardParam at2
  simp only [chooseE,oneE,incE,Equations.proj]
  change cond a (resourceBound w) (power3 (S (resourceBound w)))=_
  by_cases z:a=Z
  · rw [z,condZ,ite_eq_left rfl]
  · rw [condNZ z,ite_eq_right z]

theorem guardBasePromote (w w' a:M)(h:resourceBound w≤ₚresourceBound w'):
    guardBase w a≤ₚguardBase w' O := by
  rw [guardBaseExact,guardBaseExact,ite_eq_right (show (O:M)≠Z from Equations.nz _)]
  by_cases z:a=Z
  · rw [ite_eq_left z]
    exact leTrans h (leTrans (leStep _) (leTrans (leStep _) (power3Growth _)))
  · rw [ite_eq_right z]
    exact power3Mono _ _ (leSucc h)
theorem guardBaseTwo (w:M):lit 2≤ₚguardBase w O := by
  rw [guardBaseExact,ite_eq_right (show (O:M)≠Z from Equations.nz _)]
  exact leTrans (leSucc (leSucc (leZ _))) (power3Growth _)

#print axioms power3Growth
#print axioms power3Mono
#print axioms guardBasePromote
#print axioms guardBaseTwo
end PALogic.Spec.PA.Signed.Preproof

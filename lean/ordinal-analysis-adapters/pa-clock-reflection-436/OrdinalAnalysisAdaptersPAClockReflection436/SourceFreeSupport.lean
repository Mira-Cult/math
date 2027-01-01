import PASigmaReceiptModel436.UniformConstructors
import OrdinalAnalysisAdaptersPAClockReflection436.TermContextProfile
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 6000000
set_option linter.unusedSimpArgs false
namespace PALogic.Spec.PA.NumericSyntax.SigmaReceipt.Model
open Aperture.PRA Aperture.PRA.Packed Aperture.Bridge Aperture.Code
open PALogic.Spec.PA.NumericSyntax PALogic.Spec.PA.NumericSyntax.Model
open scoped Aperture.PRA.Packed
variable {M:Type} [Ops M] [Aperture.PRA.Model M]
attribute [local instance] Classical.propDecidable

/-- Actual raw free-variable checker, with the index/data order of
the generic source support profile. -/
def sourceFreeMask : PR 2:=two freePR (.proj 1) (.proj 0)
def sourceProfile : TermContextProfile:=.filtered sourceFreeMask

theorem sourceFreeMaskRead (i f:M):at2 sourceFreeMask i f=at2 freePR f i:=by
  unfold sourceFreeMask at2;rw [twoE,Equations.proj,Equations.proj];rfl

theorem atomFree (l neg:Bool)(a b i:M):
    at2 freePR (atomRawM l neg a b) i=
      cond (at2 varPR a i) (at2 varPR b i) (S Z):=by
  cases l <;> cases neg <;> simp only [atomRawM,ite_true,ite_false,Bool.true_eq_false,Bool.false_eq_true]
  · rw [freeAtom _ _ _ _ (Or.inl rfl)]
  · rw [freeNeg,freeAtom _ _ _ _ (Or.inl rfl)]
  · rw [freeAtom _ _ _ _ (Or.inr rfl)]
  · rw [freeNeg,freeAtom _ _ _ _ (Or.inr rfl)]

theorem atomSupportLeft (l neg:Bool)(a b n:M):
    SupportOk sourceFreeMask n a (atomRawM l neg a b):=by
  apply (supportCheckExact _ _ _ _).mpr
  intro i hi h
  rw [sourceFreeMaskRead,atomFree,condNZ h]
  exact Equations.nz _
theorem atomSupportRight (l neg:Bool)(a b n:M):
    SupportOk sourceFreeMask n b (atomRawM l neg a b):=by
  apply (supportCheckExact _ _ _ _).mpr
  intro i hi h
  rw [sourceFreeMaskRead,atomFree]
  by_cases ha:at2 varPR a i=Z
  · rw [ha,condZ];exact h
  · rw [condNZ ha];exact Equations.nz _

theorem binaryFree (d:Bool)(a b i:M):
    at2 freePR (binRawM d a b) i=
      cond (at2 freePR a i) (at2 freePR b i) (S Z):=by
  cases d
  · simp only [binRawM,Bool.false_eq_true,ite_false];rw [freeNeg,freeImp,freeNeg]
  · simp only [binRawM,ite_true];rw [freeImp,freeNeg]

theorem binaryMaskLeft (d:Bool)(a b i:M)(h:at2 sourceFreeMask i a≠Z):
    at2 sourceFreeMask i (binRawM d a b)≠Z:=by
  rw [sourceFreeMaskRead] at h ⊢
  rw [binaryFree,condNZ h]
  exact Equations.nz _
theorem binaryMaskRight (d:Bool)(a b i:M)(h:at2 sourceFreeMask i b≠Z):
    at2 sourceFreeMask i (binRawM d a b)≠Z:=by
  rw [sourceFreeMaskRead] at h ⊢
  rw [binaryFree]
  by_cases ha:at2 freePR a i=Z
  · rw [ha,condZ];exact h
  · rw [condNZ ha];exact Equations.nz _

def exRawM (x q:M):M:=pairN (lit 4) (pairN (lit 5) (pairN x (pairN (lit 4) q)))
theorem exFree (x q i:M):
    at2 freePR (exRawM x q) i=if i=x then Z else at2 freePR q i:=by
  unfold exRawM
  rw [freeNeg,freeAll]
  split
  · rfl
  · rw [freeNeg]
theorem exBinderAbsent (x q:M):at2 sourceFreeMask x (exRawM x q)=Z:=by rw [sourceFreeMaskRead,exFree,ite_eq_left rfl]
theorem exMaskChild (x q i:M)(hne:i≠x)(h:at2 sourceFreeMask i q≠Z):
    at2 sourceFreeMask i (exRawM x q)≠Z:=by
  rw [sourceFreeMaskRead] at h ⊢
  rw [exFree,ite_eq_right hne]
  exact h

theorem allBinderAbsent (x b q:M):at2 sourceFreeMask x (allRawM x b q)=Z:=by
  rw [sourceFreeMaskRead,allRawM,freeAll,ite_eq_left rfl]

theorem allMaskChild (x b q i:M)(hne:i≠x)(h:at2 sourceFreeMask i q≠Z):
    at2 sourceFreeMask i (allRawM x b q)≠Z:=by
  rw [sourceFreeMaskRead] at h ⊢
  rw [allRawM,freeAll,ite_eq_right hne,freeImp,freeAtom _ _ _ _ (Or.inr rfl),
    varVar,ite_eq_right hne,condZ]
  by_cases hb:at2 varPR b i=Z
  · rw [hb,condZ];exact h
  · rw [condNZ hb];exact Equations.nz _

theorem allBoundSupport (x b q n:M)(hf:at2 varPR b x=Z):
    SupportOk sourceFreeMask n b (allRawM x b q):=by
  apply (supportCheckExact _ _ _ _).mpr
  intro i hi h
  have hne:i≠x:=by intro e;rw [e,hf] at h;contradiction
  rw [sourceFreeMaskRead,allRawM,freeAll,ite_eq_right hne,freeImp,freeAtom _ _ _ _ (Or.inr rfl),
    varVar,ite_eq_right hne,condZ,condNZ h]
  exact Equations.nz _
#print axioms allBoundSupport
end PALogic.Spec.PA.NumericSyntax.SigmaReceipt.Model

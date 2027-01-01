import OrdinalAnalysisAdaptersPAClockReflection436.NormalizedMacroRule
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 16000000
set_option linter.unusedSimpArgs false
namespace PALogic.Spec.PA.Signed.NormalizedMacro
open Aperture.Bridge Aperture.Code Aperture.PRA Aperture.PRA.Packed
open PALogic.Spec.PA.Signed PALogic.Spec.PA.Signed.Identity
open PALogic.Spec.PA.Signed.MacroPrefix
open PALogic.Spec.PA.Signed.MacroPrefix.RawFamily
open scoped Aperture.PRA.Packed
variable {M:Type} [Ops M] [Model M]
attribute [local instance] Classical.propDecidable
private theorem nonAbsZero : (Z:M)≠lit 3:=litNe 0 3 (by decide)
private theorem nonAbsOne : (O:M)≠lit 3:=litNe 1 3 (by decide)

/-- The actual fixed signed principal dispatcher has only raw positive
or negative formula children; even its zero placeholder is not an
absence literal. This proof reads the real numerical tag cases. -/
theorem principalChildrenSafe (a n:M):
    F (F (G (PALogic.Spec.PA.Signed.principalM a n)))≠lit 3∧
    F (G (G (PALogic.Spec.PA.Signed.principalM a n)))≠lit 3:=by
  unfold PALogic.Spec.PA.Signed.principalM PALogic.Spec.PA.Signed.principalPR at2
  let v:=push a (push n Fin.elim0)
  change F (F (G (eval _ v)))≠lit 3∧F (G (G (eval _ v)))≠lit 3
  have sg:eval (one first (.proj 0)) v=F a:=by rw [oneE,Equations.proj,fE];rfl
  have tw:eval (constant 2) v=lit 2:=constE _ _
  by_cases h:F a<ₚlit 2
  · rw [ltIfYes _ _ _ _ v (by rw [sg,tw];exact h)]
    simp only [eqIfE',chooseE,oneE,constE,pairE,principalNode,Equations.proj,fE,gE,Equations.zero,positivePR,negativePR]
    have hv0:v 0=a:=rfl
    simp only [hv0]
    by_cases t3:F (G a)=lit 3
    · simp only [ite_eq_left t3]
      by_cases z:F a=Z
      · simp only [z,condZ,fstPair,sndPair];exact ⟨nonAbsOne,nonAbsZero⟩
      · simp only [condNZ z,fstPair,sndPair];exact ⟨nonAbsZero,nonAbsOne⟩
    · simp only [ite_eq_right t3]
      by_cases t4:F (G a)=lit 4
      · simp only [ite_eq_left t4,fstPair,sndPair]
        by_cases z:F a=Z
        · simp only [z,condZ,fstPair,fstZ];exact ⟨nonAbsOne,nonAbsZero⟩
        · simp only [condNZ z,fstPair,fstZ];exact ⟨nonAbsZero,nonAbsZero⟩
      · simp only [ite_eq_right t4]
        by_cases t5:F (G a)=lit 5
        · simp only [ite_eq_left t5]
          by_cases z:F a=Z
          · simp only [z,condZ,fstPair,sndPair,fstZ];exact ⟨nonAbsZero,nonAbsZero⟩
          · simp only [condNZ z,fstPair,sndPair,fstZ];exact ⟨nonAbsOne,nonAbsZero⟩
        · simp only [ite_eq_right t5,sndZ,fstZ];exact ⟨nonAbsZero,nonAbsZero⟩
  · rw [ltIfNo _ _ _ _ v (by rw [sg,tw];exact (leOrLt _ _).resolve_right h),Equations.zero];simp only [sndZ,fstZ]
    exact ⟨nonAbsZero,nonAbsZero⟩

theorem rawBranchSafe (f:RawFamily)(L:Law f M)(p i:M)(h:f.valid p):F (G (G (G (f.ruleM p i))))≠lit 3:=by
  rw [(L.localRule p i h).2.1,RawFamily.viewBranch]
  have a:=principalChildrenSafe (f.principalM p) (f.witnessM p i)
  split
  · split
    · exact a.1
    · exact a.2
  · exact a.1

theorem ruleBranchSafe (f:RawFamily)(L:Law f M)(s i:M)(h:Valid f s):F (G (G (G (ruleM f s i))))≠lit 3:=by
  rcases casesValid f s h with ⟨p,r,hp,hm,rfl⟩|⟨p,r,j,hp,hm,t,rfl⟩
  · rw [ruleNormal]
    by_cases d:f.tagM p i=lit 8
    · rw [ite_eq_left d,NormalizedIdentity.viewM,sndPair,sndPair,sndPair];exact rawBranchSafe f L p i hp
    · rw [ite_eq_right d]
      by_cases e:f.tagM p i=lit 4∧i=Z
      · rw [ite_eq_left e,NormalizedIdentity.viewM,sndPair,sndPair,sndPair,fstPair];exact litNe 2 3 (by decide)
      · rw [ite_eq_right e];exact rawBranchSafe f L p i hp
  · rw [rulePending,NormalizedIdentity.viewM,sndPair,sndPair,sndPair];exact (principalChildrenSafe (f.principalM p) (f.witnessM p j)).2
#print axioms ruleBranchSafe
end PALogic.Spec.PA.Signed.NormalizedMacro

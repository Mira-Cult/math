import OrdinalAnalysisAdaptersBuchholzPi11Proof436.ReadyColumnEquiv
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 4096
set_option linter.unusedSimpArgs false
namespace ParameterFreeReaders.Buchholz.ID.Candidates
open ParameterFreeReaders Aperture.Bridge
variable {B : Bank}
theorem freshFamilyEquivReady (history : PR 2) (p : PR 3) (Q : Formula) :
    Nonempty {d : InstEquiv B (runtimeTruth history p) (slice (shiftPred (packFamily Q)) (.var 0)) Q // d.ready history p} := by
  unfold shiftPred
  rw [packFamilyParam]
  let V:=Q.subst (subLift (subLift (fun n=>.var (n+1))))
  change Nonempty {d : InstEquiv B (runtimeTruth history p) (slice (packFamily V) (.var 0)) Q // d.ready history p}
  let d:=sliceFamilyEquiv (B:=B) history p V (.var 0)
  have e : V.subst (fun | 0=>.var 0 | 1=>(NTerm.var 0).rename Nat.succ | i+2=>.var (i+1))=Q := by
    unfold V
    rw [Formula.subst_comp]
    have h : (fun n=>(subLift (subLift (fun n=>NTerm.var (n+1))) n).subst
      (fun | 0=>.var 0 | 1=>(NTerm.var 0).rename Nat.succ | i+2=>.var (i+1)))=NTerm.var := by
      funext n; cases n with
      | zero=>rfl
      | succ n=>cases n <;> rfl
    rw [h,Formula.subst_var]
  rw [←e]
  -- after replacement, the occurrence inside V must stay external; transport through a named target
  exact ⟨⟨d,sliceFamilyEquiv_ready _ _ _ _⟩⟩

theorem packedNextEquivReady (history : PR 2) (p : PR 3) (A K : Formula) (W : WitnessData) :
    Nonempty {d : InstEquiv B (runtimeTruth history p)
      (slice (shiftPred (slice (packColumns A K (packFamily (packWitness W))) (.num 2))) (.var 0))
      (packWitness W) // d.ready history p} := by
  obtain ⟨⟨d,hd⟩⟩:=freshFamilyEquivReady (B:=B) history p (packWitness W)
  let c:=columnEquiv (B:=B) history p A K (packFamily (packWitness W)) 2 (by decide)
  have hc:=columnEquiv_ready (B:=B) history p A K (packFamily (packWitness W)) 2 (by decide)
  let a:=sliceEquiv (instEquivParam c (fun n=>NTerm.var (n+1))) (.var 0)
  have ha : a.ready history p := sliceEquiv_ready _ _ _ _ (instEquivParam_ready _ _ _ _ hc)
  exact ⟨⟨instEquivTrans a d,instEquivTrans_ready _ _ _ _ ha hd⟩⟩
#print axioms packedNextEquivReady
end ParameterFreeReaders.Buchholz.ID.Candidates

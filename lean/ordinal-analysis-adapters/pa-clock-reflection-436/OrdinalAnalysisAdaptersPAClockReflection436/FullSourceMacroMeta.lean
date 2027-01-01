import OrdinalAnalysisAdaptersPAClockReflection436.FullSourceMacroProper
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 5000000
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
namespace PALogic.Spec.PA.Signed.Preproof.FullSource
open Aperture.Bridge Aperture.Code Aperture.PRA Aperture.PRA.Packed
open PALogic.Spec.PA.Signed PALogic.Spec.PA.Signed.Preproof
open PALogic.Spec.PA.Signed.MacroPrefix PALogic.Spec.PA.Signed.NormalizedMacro
open Aperture.PRA.LiteralDiagonal.Model Aperture.PRA.LiteralDiagonal.StepDown
open Aperture.PRA.LiteralDiagonal.StepDown.SmallRank
open BeeperPA.Ordinal.Coding.Model
open scoped Aperture.PRA.Packed
attribute [local instance] Classical.propDecidable
variable {M:Type}[Ops M][Model M]
private theorem nL (a b:Nat)(h:a≠b):(lit a:M)≠lit b:=fun e=>h (litInjective a b e)
private theorem finishNotResource (p r:M):F (finishM p r)≠lit 2:=by
  unfold finishM;split <;> rw [fstPair]
  · exact nL 0 2 (by decide)
  · exact nL 1 2 (by decide)

theorem macroResourceOutput (m:SourceMacro)(s i:M)(h:Valid m.rawFamily s)(t:F (advance m.rawFamily s i)=lit 2):
    ∃ n:M,G (advance m.rawFamily s i)=ResourceIdentity.resourceLeaf n:=by
  let f:=m.rawFamily
  rcases casesValid f s h with ⟨p,r,hp,hm,rfl⟩|⟨p,r,j,hp,hm,b,rfl⟩
  · rw [advanceNormal] at t ⊢
    by_cases e:f.tagM p i=lit 8
    · rw [ite_eq_left e,fstPair] at t;exact False.elim (nL 0 2 (by decide) t)
    · rw [ite_eq_right e] at t ⊢
      by_cases z:f.tagM p i=lit 4∧i=Z
      · rw [ite_eq_left z,sndPair];exact ⟨_,rfl⟩
      · rw [ite_eq_right z] at t;exact False.elim (finishNotResource _ _ t)
  · rw [advancePending] at t;exact False.elim (finishNotResource _ _ t)

theorem macroRawMeta (m:SourceMacro)(s i d:M)(h:Valid m.rawFamily s):
    cutM (macroRawChild m s i d)=Z∧accM (macroRawChild m s i d)=Z:=by
  let a:=advance m.rawFamily s i
  have v:=advanceValid m.rawFamily m.law s i h
  change OutputValid m.rawFamily a at v
  unfold macroRawChild
  dsimp only
  rcases v with ⟨t,hv⟩|⟨t,hv⟩|⟨t,hv⟩
  · rw [ite_eq_left t];exact ⟨(macroFields m _ d).2.2.2.1,(macroFields m _ d).2.2.2.2⟩
  · rw [ite_eq_right (show F a≠Z from fun e=>Equations.nz _ (t.symm.trans e)),ite_eq_left t]
    have f:=UnifiedSource.fields (lit 2) (G a) d
    change cutM (UnifiedSource.leafM (lit 2) (G a) d)=Z∧accM (UnifiedSource.leafM (lit 2) (G a) d)=Z
    rw [f.2.2.2.1,f.2.2.2.2.1];unfold UnifiedSource.cutOf;rw [ite_eq_left rfl]
    exact ⟨rfl,rfl⟩
  · rw [ite_eq_right (show F a≠Z from fun e=>Equations.nz _ (t.symm.trans e)),ite_eq_right (show F a≠O from fun e=>nL 2 1 (by decide) (t.symm.trans e))]
    obtain ⟨n,en⟩:=macroResourceOutput m s i h t
    rw [en]
    exact ⟨(ResourceIdentity.resourceLeafFields n).2.2.2.1,(ResourceIdentity.resourceLeafFields n).2.2.2.2.1⟩

theorem macroChildMeta (m:SourceMacro)(s i d:M)(h:Valid m.rawFamily s):
    let q:=SmallPadding.padM (macroRawChild m s i d) Z (commonTail m.rawFamily s i) Z (childTail m.rawFamily s i)
    cutM q=Z∧accM q=Z:=by
  dsimp only
  have r:=macroRawProper m s i d h
  have e:=r.2.1.trans (outputRankExact _ m.law s i h)
  have pad:=SmallPadding.padProper leafCheckPR _ Z (commonTail m.rawFamily s i) Z (childTail m.rawFamily s i)
    r.1 e (.inr ⟨rfl,padBound _ m.law s i h⟩) (fun h=>False.elim (notLT _ h))
  rw [pad.2.2.2.1,pad.2.2.2.2]
  exact macroRawMeta m s i d h
#print axioms macroChildMeta
end PALogic.Spec.PA.Signed.Preproof.FullSource

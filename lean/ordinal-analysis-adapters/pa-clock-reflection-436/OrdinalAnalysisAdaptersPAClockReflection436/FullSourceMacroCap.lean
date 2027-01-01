import OrdinalAnalysisAdaptersPAClockReflection436.FullSourceMacroProper
import OrdinalAnalysisAdaptersPAClockReflection436.FullSourceMPMeta
import OrdinalAnalysisAdaptersPAClockReflection436.SourcePaddingCap
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 5000000
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
namespace PALogic.Spec.PA.Signed.Preproof.FullSource
open Aperture.Bridge Aperture.Code Aperture.PRA Aperture.PRA.Packed
open PALogic.Spec.PA.Signed PALogic.Spec.PA.Signed.Preproof
open PALogic.Spec.PA.Signed.MacroPrefix
open PALogic.Spec.PA.Signed.NormalizedMacro
open Aperture.PRA.LiteralDiagonal.Model Aperture.PRA.LiteralDiagonal.StepDown
open Aperture.PRA.LiteralDiagonal.StepDown.SmallRank
open BeeperPA.Ordinal.Coding.Model OrdinalProperties.Goodstein.Model
open scoped Aperture.PRA.Packed
attribute [local instance] Classical.propDecidable
variable {M:Type}[Ops M][Model M]
private theorem nL (a b:Nat)(h:a≠b):(lit a:M)≠lit b:=fun e=>h (litInjective a b e)

theorem macroCoreCapBound (m:SourceMacro)(s d N:M):
    coreCap leafCapPR (macroNodeM (macroIndex m) m s d)≤ₚN↔
      MacroPrefix.crossBudget d≤ₚN∧crossBudget d≤ₚN∧NormalizedMacro.cap m.rawFamily s≤ₚN:=by
  rw [sourceCoreCapBound _ _ _ (macroFields m s d).1,(macroFields m s d).2.1,macroLeafCap,normMaxLe,normMaxLe]
  constructor
  · exact fun h=>h.2
  · intro h
    exact ⟨((NormalizedMacro.capBounds _ _ _).mp h.2.2).1,h⟩

private theorem finishNotResource (p r:M):F (finishM p r)≠lit 2:=by
  unfold finishM;split <;> rw [fstPair]
  · exact nL 0 2 (by decide)
  · exact nL 1 2 (by decide)

theorem macroResourceTag (m:SourceMacro)(s i:M)(h:Valid m.rawFamily s)(t:F (advance m.rawFamily s i)=lit 2):
    at1 Preproof.tag (G (advance m.rawFamily s i))=lit 1:=by
  let f:=m.rawFamily
  rcases casesValid f s h with ⟨p,r,hp,hm,rfl⟩|⟨p,r,j,hp,hm,b,rfl⟩
  · rw [advanceNormal] at t ⊢
    by_cases e:f.tagM p i=lit 8
    · rw [ite_eq_left e,fstPair] at t;exact False.elim (nL 0 2 (by decide) t)
    · rw [ite_eq_right e] at t ⊢
      by_cases z:f.tagM p i=lit 4∧i=Z
      · rw [ite_eq_left z,sndPair];exact (ResourceIdentity.resourceLeafFields _).1
      · rw [ite_eq_right z] at t;exact False.elim (finishNotResource _ _ t)
  · rw [advancePending] at t;exact False.elim (finishNotResource _ _ t)

theorem macroRawCap (m:SourceMacro)(s i d N:M)(h:Valid m.rawFamily s)
    (hc:coreCap leafCapPR (macroNodeM (macroIndex m) m s d)≤ₚN)(hi:i≤ₚN):
    coreCap leafCapPR (macroRawChild m s i d)≤ₚN:=by
  have old:=(macroCoreCapBound m s d N).mp hc
  have bound:=capStep m s i N h old.2.2 hi
  let a:=advance m.rawFamily s i
  have v:=advanceValid m.rawFamily m.law s i h
  change OutputValid m.rawFamily a at v
  change outputCap m.rawFamily a≤ₚN at bound
  unfold macroRawChild
  dsimp only
  rcases v with ⟨t,hv⟩|⟨t,hv⟩|⟨t,hv⟩
  · rw [ite_eq_left t]
    rw [←decodePair a,t,outputCapMacro] at bound
    exact (macroCoreCapBound m _ d N).mpr ⟨old.1,old.2.1,bound⟩
  · rw [ite_eq_right (show F a≠Z from fun e=>Equations.nz _ (t.symm.trans e)),ite_eq_left t]
    rw [←decodePair a,t,outputCapIdentity] at bound
    exact (oldCap2 _ d N).mpr ⟨old.1,old.2.1,((ResourceIdentity.capBounds _ _).mp bound).1,bound⟩
  · rw [ite_eq_right (show F a≠Z from fun e=>Equations.nz _ (t.symm.trans e)),ite_eq_right (show F a≠O from fun e=>nL 2 1 (by decide) (t.symm.trans e))]
    rw [←decodePair a,t,outputCapResource] at bound
    change coreCap leafCapPR (G a)≤ₚN
    rw [capResource leafCapPR leafCheckPR _ (hv _) (macroResourceTag m s i h t)]
    exact bound

theorem macroPaddedCap (m:SourceMacro)(s i d N:M)(h:Valid m.rawFamily s)
    (hc:coreCap leafCapPR (macroNodeM (macroIndex m) m s d)≤ₚN)(hi:i≤ₚN):
    coreCap leafCapPR (SmallPadding.padM (macroRawChild m s i d) Z (commonTail m.rawFamily s i) Z (childTail m.rawFamily s i))≤ₚN:=
  SmallPadding.padCap leafCheckPR leafCapPR _ _ _ _ _ N (macroChildProper m s i d Z h).1 (macroRawCap m s i d N h hc hi)

#print axioms macroPaddedCap
end PALogic.Spec.PA.Signed.Preproof.FullSource

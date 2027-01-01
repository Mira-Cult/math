import OrdinalAnalysisAdaptersPAClockReflection436.FullSourceLeafRead
import OrdinalAnalysisAdaptersPAClockReflection436.UnifiedSourceCapRead
import OrdinalAnalysisAdaptersPAClockReflection436.SourceLeafCapCore
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 5000000
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
namespace PALogic.Spec.PA.Signed.Preproof.FullSource
open Aperture.Bridge Aperture.Code Aperture.PRA Aperture.PRA.Packed
open Aperture.PRA.LiteralDiagonal.Model Aperture.PRA.LiteralDiagonal.StepDown
open PALogic.Spec.PA.Signed PALogic.Spec.PA.Signed.Preproof
open PALogic.Spec.PA.Signed.MacroPrefix
open BeeperPA.Ordinal.Coding.Model OrdinalProperties.Goodstein.Model
open scoped Aperture.PRA.Packed
attribute [local instance] Classical.propDecidable
variable {M:Type}[Ops M][Model M]
private theorem nL (a b:Nat)(h:a≠b):(lit a:M)≠lit b:=fun e=>h (litInjective a b e)
theorem oldLeafCap (t s d:M)(ht:∀ m:SourceMacro,t≠lit (macroIndex m))(ha:t≠lit 10):
    at1 leafCapPR (UnifiedSource.leafM t s d)=
      normMax (MacroPrefix.crossBudget d) (normMax (crossBudget d)
        (UnifiedSource.leafCap (UnifiedSource.leafM t s d))):=by
  let p:=UnifiedSource.leafM t s d
  obtain ⟨_,_,_,_,_,t',s',d'⟩:=UnifiedSource.fields t s d
  unfold leafCapPR at1
  rw [normMaxExact,normMaxExact,oneE,crossBudgetExact]
  have ed:eval auxP (push p Fin.elim0)=d:=d'
  rw [ed,←MacroPrefix.crossBudget]
  rw [macroChoiceOther]
  · rw [eqIfE',constE]
    change normMax (MacroPrefix.crossBudget d) (normMax (crossBudget d)
      (if SourceLeaf.familyM p=lit 10 then _ else UnifiedSource.leafCap p))=_
    rw [t',ite_eq_right ha]
  · intro m
    change SourceLeaf.familyM p≠lit (macroIndex m)
    rw [t'];exact ht m

theorem oldLeafCapBound (t s d N:M)(ht:∀ m:SourceMacro,t≠lit (macroIndex m))(ha:t≠lit 10):
    at1 leafCapPR (UnifiedSource.leafM t s d)≤ₚN↔
      MacroPrefix.crossBudget d≤ₚN∧crossBudget d≤ₚN∧
      resourceBound (UnifiedSource.endOf t s)≤ₚN∧UnifiedSource.ownCap t s≤ₚN:=by
  rw [oldLeafCap _ _ _ ht ha,normMaxLe,normMaxLe,UnifiedSource.capBound]
  tauto

theorem oldCoreCapBound (t s d N:M)(ht:∀ m:SourceMacro,t≠lit (macroIndex m))(ha:t≠lit 10):
    coreCap leafCapPR (UnifiedSource.leafM t s d)≤ₚN↔
      MacroPrefix.crossBudget d≤ₚN∧crossBudget d≤ₚN∧
      resourceBound (UnifiedSource.endOf t s)≤ₚN∧UnifiedSource.ownCap t s≤ₚN:=by
  have f:=UnifiedSource.fields t s d
  rw [sourceCoreCapBound _ _ _ f.1,f.2.1,oldLeafCapBound _ _ _ _ ht ha]
  tauto

theorem macroLeafCap (m:SourceMacro)(s d:M):
    at1 leafCapPR (macroNodeM (macroIndex m) m s d)=normMax (MacroPrefix.crossBudget d)
      (normMax (crossBudget d) (NormalizedMacro.cap m.rawFamily s)):=by
  let p:=macroNodeM (macroIndex m) m s d
  have f:=nodeFields (lit 7:M) (NormalizedMacro.endM m.rawFamily s) (NormalizedMacro.rankM m.rawFamily s) Z Z (pairN (lit (macroIndex m)) s) d Z Z
  rw [←macroNodeExact] at f
  have ht:SourceLeaf.familyM p=lit (macroIndex m):=by unfold SourceLeaf.familyM SourceLeaf.familyP at1;rw [oneE];change F (at1 dataP p)=_;rw [f.2.2.2.2.2.1,fstPair]
  have hs:SourceLeaf.stateM p=s:=by unfold SourceLeaf.stateM SourceLeaf.stateP at1;rw [oneE];change G (at1 dataP p)=_;rw [f.2.2.2.2.2.1,sndPair]
  unfold leafCapPR at1
  rw [normMaxExact,normMaxExact,oneE,crossBudgetExact]
  have ed:eval auxP (push p Fin.elim0)=d:=f.2.2.2.2.2.2.1
  rw [ed,←MacroPrefix.crossBudget,macroChoiceRead m _ _ _ _ ht,oneE]
  change normMax (MacroPrefix.crossBudget d) (normMax (crossBudget d) (NormalizedMacro.cap m.rawFamily (SourceLeaf.stateM p)))=_
  rw [hs];try rfl

theorem arithLeafCap (s d:M):
    at1 leafCapPR (arithNodeM s d)=normMax (MacroPrefix.crossBudget d)
      (normMax (crossBudget d) (at1 Arithmetic.Proper.capPR s)):=by
  let p:=arithNodeM s d
  have f:=nodeFields (lit 7:M) (Arithmetic.arithSeq s) (at1 Arithmetic.Proper.rankPR s) Z Z (pairN (lit 10) s) d Z Z
  rw [←arithNodeExact] at f
  have ht:SourceLeaf.familyM p=lit 10:=by unfold SourceLeaf.familyM SourceLeaf.familyP at1;rw [oneE];change F (at1 dataP p)=_;rw [f.2.2.2.2.2.1,fstPair]
  have hs:SourceLeaf.stateM p=s:=by unfold SourceLeaf.stateM SourceLeaf.stateP at1;rw [oneE];change G (at1 dataP p)=_;rw [f.2.2.2.2.2.1,sndPair]
  unfold leafCapPR at1
  rw [normMaxExact,normMaxExact,oneE,crossBudgetExact]
  have ed:eval auxP (push p Fin.elim0)=d:=f.2.2.2.2.2.2.1
  rw [ed,←MacroPrefix.crossBudget,macroChoiceOther]
  · rw [eqIfE',constE,ite_eq_left (show eval SourceLeaf.familyP (push p Fin.elim0)=lit 10 from ht),oneE]
    change normMax (MacroPrefix.crossBudget d) (normMax (crossBudget d) (at1 Arithmetic.Proper.capPR (SourceLeaf.stateM p)))=_
    rw [hs];try rfl
  · intro m
    change SourceLeaf.familyM p≠lit (macroIndex m)
    rw [ht]
    cases m <;> exact nL _ _ (by decide)

#print axioms oldCoreCapBound
#print axioms macroLeafCap
#print axioms arithLeafCap
end PALogic.Spec.PA.Signed.Preproof.FullSource

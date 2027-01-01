import OrdinalAnalysisAdaptersPAClockReflection436.CompleteSourcePairedRead
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 5000000
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
namespace PALogic.Spec.PA.Signed.Preproof.CompleteSource
open Aperture.Bridge Aperture.Code Aperture.PRA Aperture.PRA.Packed
open PALogic.Spec.PA.Signed PALogic.Spec.PA.Signed.Preproof
open PALogic.Spec.PA.Signed.MacroPrefix
open Aperture.PRA.LiteralDiagonal.Model
open scoped Aperture.PRA.Packed
attribute [local instance] Classical.propDecidable
variable {M:Type}[Ops M][Model M]
private theorem nL (a b:Nat)(h:a≠b):(lit a:M)≠lit b:=fun e=>h (litInjective a b e)

theorem pairedLeafCap (s d:M):at1 leafCapPR (pairedNodeM s d)=
    normMax (MacroPrefix.crossBudget d) (normMax (crossBudget d) (PairedProper.cap s)):=by
  let p:=pairedNodeM s d
  obtain ⟨_,_,_,_,_,ht,hs,hd⟩:=pairedFields s d
  unfold leafCapPR at1
  rw [eqIfE',constE,ite_eq_left (show eval SourceLeaf.familyP (push p Fin.elim0)=lit 11 from ht),normMaxExact,normMaxExact,oneE,crossBudgetExact]
  have ed:eval auxP (push p Fin.elim0)=d:=hd
  rw [ed,←MacroPrefix.crossBudget,oneE]
  change normMax (MacroPrefix.crossBudget d) (normMax (crossBudget d) (PairedProper.cap (SourceLeaf.stateM p)))=_
  rw [hs]

theorem prefixLeafCap (s d:M):at1 leafCapPR (prefixNodeM s d)=
    normMax (MacroPrefix.crossBudget d) (normMax (crossBudget d) (PairedPrefix.cap s)):=by
  let p:=prefixNodeM s d
  obtain ⟨_,_,_,_,_,ht,hs,hd⟩:=prefixFields s d
  unfold leafCapPR at1
  rw [eqIfE',constE,ite_eq_right (show eval SourceLeaf.familyP (push p Fin.elim0)≠lit 11 from fun e=>nL 12 11 (by decide) (ht.symm.trans e)),eqIfE',constE,
      ite_eq_left (show eval SourceLeaf.familyP (push p Fin.elim0)=lit 12 from ht),normMaxExact,normMaxExact,oneE,crossBudgetExact]
  have ed:eval auxP (push p Fin.elim0)=d:=hd
  rw [ed,←MacroPrefix.crossBudget,oneE]
  change normMax (MacroPrefix.crossBudget d) (normMax (crossBudget d) (PairedPrefix.cap (SourceLeaf.stateM p)))=_
  rw [hs]

theorem pairedCoreCapBound (s d N:M):
    coreCap leafCapPR (pairedNodeM s d)≤ₚN↔
      MacroPrefix.crossBudget d≤ₚN∧crossBudget d≤ₚN∧PairedProper.cap s≤ₚN:=by
  have f:=pairedFields s d
  rw [sourceCoreCapBound _ _ _ f.1,f.2.1,pairedLeafCap,normMaxLe,normMaxLe]
  exact ⟨fun h=>h.2,fun h=>⟨((PairedProper.capBounds _ _).mp h.2.2).1,h⟩⟩

theorem prefixCoreCapBound (s d N:M):
    coreCap leafCapPR (prefixNodeM s d)≤ₚN↔
      MacroPrefix.crossBudget d≤ₚN∧crossBudget d≤ₚN∧PairedPrefix.cap s≤ₚN:=by
  have f:=prefixFields s d
  rw [sourceCoreCapBound _ _ _ f.1,f.2.1,prefixLeafCap,normMaxLe,normMaxLe]
  exact ⟨fun h=>h.2,fun h=>⟨by
    have v:=h.2.2;rw [PairedPrefix.capExact,normMaxLe] at v;exact v.1,h⟩⟩

#print axioms pairedCoreCapBound
#print axioms prefixCoreCapBound
end PALogic.Spec.PA.Signed.Preproof.CompleteSource

import ArchivePARaw
import FirstOnlyCap
import ModeAcaFirstChecked

/-! Actual raw first-order graph-profile admission and output of the
original selected arithmetic compiler. -/
set_option autoImplicit false
set_option linter.unusedSimpArgs false
namespace Subclock.FiniteType.Extract.PAFirstOrder
open Subclock.Deduction Subclock.Deduction.Aca
open Subclock.Deduction.Aca.Model
open Aperture.Bridge (PR)
open ArithmeticCalculusL2
open ArithmeticCalculusL2.Scoped (F)
open Z3Source (Pf infer)
theorem rawSentenceExact (p:PR 2):rawSentence p=firstOrderSentence p:=by
  simp [rawSentence,ant,normCtx,firstOrderSentence,gFor,GraphPlan.normContext,List.map_map,Function.comp_def,goal]

theorem actualFirstOrderInput (p:PR 2)(d:Deriv arithmeticLeaves [] (WOSource.sentence p)):
    ∃ l pf,FirstOrderInput l p pf := by
  obtain ⟨pf,h,s⟩:=actualRawFirstOnly p d
  obtain ⟨l,hl⟩:=firstOnlyCap 0 2 pf h
  exact ⟨l,pf,hl,by rwa [←rawSentenceExact]⟩

theorem actualPACompile (p:PR 2)(d:Deriv arithmeticLeaves [] (WOSource.sentence p)):
    ∃ l pf,(compileFirstOrderChecked l p pf).isSome=true := by
  obtain ⟨l,pf,h⟩:=actualFirstOrderInput p d
  exact ⟨l,pf,(compileFirstOrderChecked_spec l p pf).mpr h⟩

#print axioms actualRawFirstOnly
#print axioms actualFirstOrderInput
#print axioms actualPACompile
end Subclock.FiniteType.Extract.PAFirstOrder

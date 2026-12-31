import OrdinalAnalysisAdaptersBuchholzFiniteOrder436.HenkinCostCollapse
import OrdinalAnalysisAdaptersBuchholzFiniteOrder436.HenkinCombinedHostGrammar
set_option autoImplicit false
open scoped Classical
namespace FiniteOrderAnalysis.HenkinRelativeWordOrder.NumericInterpretation.Host
open Z3Source Z3Source.Diagram
open Aperture.Bridge Aperture.Formula Aperture.Names Aperture.Names.Mixed
open Aperture.Names.Mixed.Numerics
open FiniteOrderAnalysis.HenkinDefinableOrders
open FiniteOrderAnalysis.HenkinStandardNumerals
open FiniteOrderAnalysis.HenkinCollapseNumericRules
open FiniteOrderAnalysis.HenkinDecoratedWords (membershipExists)
noncomputable section

theorem typedCombinedGrammar (g N : Nat) : Grammar (Codes.costCombined g N) := by
  let M:=Classical.choice (someDiagram (g+2))
  let B : Base:=⟨g+2,by omega,M⟩
  let D:=Classical.choice (membershipExists (B:=B))
  let T : ExposureTables B := ⟨Classical.choice ((childrenSpec B).existsScan),
    Classical.choice ((exposureSpec B).existsScan),Classical.choice ((generatorSpec B).existsScan)⟩
  let K:=Classical.choice ((boundSpec B).existsScan)
  let E:=Classical.choice ((extSpec B).existsScan)
  let a:=Realized.typedCombined D T K E g N (Nat.le_refl _)
  obtain ⟨R⟩:=a.param.evaluator.existsBank
  obtain ⟨H,hH⟩:=Parameter.Bank.globalExists R
  have h:=grammar a.interpretation R hH
  rw [a.exact] at h
  exact h

theorem typedCombinedWF (g N : Nat) : WellFounded (before (Codes.costCombined g N)) := by
  let h:=typedCombinedStock g N (g+2) (Nat.le_refl _)
  let i : Aperture.Tier.Source.Target.Input (g+2) :=
    ⟨Codes.costComparator g N,Classical.choose h,Classical.choose_spec h⟩
  exact Aperture.Tier.Source.Target.wellFounded i

#print axioms typedCombinedGrammar
#print axioms typedCombinedWF
end
end FiniteOrderAnalysis.HenkinRelativeWordOrder.NumericInterpretation.Host

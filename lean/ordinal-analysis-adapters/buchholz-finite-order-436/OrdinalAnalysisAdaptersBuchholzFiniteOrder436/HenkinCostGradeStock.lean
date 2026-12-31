import OrdinalAnalysisAdaptersBuchholzFiniteOrder436.CostCanonicalGradeCut
import OrdinalAnalysisAdaptersBuchholzFiniteOrder436.HenkinCostStockCut
set_option autoImplicit false
set_option linter.unusedSimpArgs false
open scoped Classical
namespace FiniteOrderAnalysis.HenkinCostAccessibility
open Z3Source Z3Source.Diagram
open Aperture.Bridge Aperture.Formula Aperture.Names Aperture.Names.Mixed
open Aperture.Names.Mixed.Numerics
open FiniteOrderAnalysis.HenkinDefinableOrders FiniteOrderAnalysis.HenkinOrderProduct
open FiniteOrderAnalysis.HenkinNumericRecursion FiniteOrderAnalysis.HenkinPRAModel
open FiniteOrderAnalysis.HenkinRelativeWordOrder
open ClassicalBuchholz.FullObject.Compare
open ClassicalBuchholz.DecoratedWordNumeric
open FiniteTrace.LazyFlat
open Aperture.PRA (Z O at3)
noncomputable section
variable {B : Base}

def naturalCutPRAt (g N : Nat) : PR 2 :=
  FiniteTrace.LazyNumeric.three (costCutPR costNaturalPR ((sortedRosterAt g N).map certSourceCode))
    .zero (.proj 0) (.proj 1)

theorem naturalCutExactAt (g N : Nat) (a b : Q B) :
    FiniteOrderAnalysis.HenkinOrderProduct.below (naturalCutPRAt g N) a b↔at3 (costCutPR costNaturalPR ((sortedRosterAt g N).map certSourceCode)) Z a b=O := by
  unfold FiniteOrderAnalysis.HenkinOrderProduct.below naturalCutPRAt
  change Aperture.PRA.at2 _ a b=S 0↔_
  unfold Aperture.PRA.at2
  rw [FiniteTrace.LazyNumeric.threeE]
  simp only [Aperture.PRA.Equations.zero,Aperture.PRA.Equations.proj,Aperture.PRA.push,Fin.cases_zero,Fin.cases_succ,
    show (1:Fin 2)=Fin.succ 0 by rfl]
  rw [Aperture.PRA.O,succExact,zeroExact]

/-- Literal source Stock proof for every fixed cut of arbitrary finite-grade
cost labels over the ordinary numerical support order. The actual
canonical leaf order embeds strictly into this safe prefix superset. -/
theorem naturalCutStockAt (g N k : Nat) (hk : g+2≤k) :
    ∃ q : Pf,infer (Ctx.empty k) q=some ⟨[],[WO (formula (naturalCutPRAt g N))]⟩ := by
  have hk2 : 2≤k := by omega
  apply noBadStock hk2
  intro M
  let B : Base := ⟨k,hk2,M⟩
  have h:=exactGradeCutSource (B:=B) g N hk (fun _ t u=>seenLt t u) (natNoBad B)
    naturalLinear costNaturalPR Z (naturalExact Z)
  exact NoBad.mono h (fun a b h=>(naturalCutExactAt g N a b).mp h)

#print axioms naturalCutStockAt
end
end FiniteOrderAnalysis.HenkinCostAccessibility

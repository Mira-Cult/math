import OrdinalAnalysisAdaptersBuchholzFiniteOrder436.CostCanonicalCutEmbedding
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

theorem naturalExact (p a b : Q B) : a<b↔at3 costNaturalPR p a b=O := by
  have nz : (Z:Q B)≠O := (Aperture.PRA.Equations.nz (Z:Q B)).symm
  unfold costNaturalPR at3
  rw [ClassicalBuchholz.RelativeNumeric.ModelSyntax.ltIfM]
  simp only [Aperture.PRA.Equations.proj,Aperture.PRA.push,Fin.cases_zero,Fin.cases_succ,
    show (1:Fin 3)=Fin.succ 0 by rfl,show (2:Fin 3)=Fin.succ (Fin.succ 0) by rfl,
    packedLT,Aperture.PRA.incE,Aperture.PRA.Equations.zero]
  by_cases h:a<b
  · simp [h,Aperture.PRA.O]
  · simp [h,nz]

theorem naturalLinear : RelativeCompare.LinearBase (fun a b : Q B=>a<b) where
  trans _ _ _ := Numerics.lt_trans
  irrefl a := Numerics.not_lt (Numerics.le_refl a)
  total a b := Numerics.trichotomy a b

def naturalCutPR (N : Nat) : PR 2 :=
  FiniteTrace.LazyNumeric.three (costCutPR costNaturalPR ((sortedRoster N).map certSourceCode))
    .zero (.proj 0) (.proj 1)

theorem naturalCutExact (N : Nat) (a b : Q B) :
    FiniteOrderAnalysis.HenkinOrderProduct.below (naturalCutPR N) a b↔at3 (costCutPR costNaturalPR ((sortedRoster N).map certSourceCode)) Z a b=O := by
  unfold FiniteOrderAnalysis.HenkinOrderProduct.below naturalCutPR
  change Aperture.PRA.at2 _ a b=S 0↔_
  unfold Aperture.PRA.at2
  rw [FiniteTrace.LazyNumeric.threeE]
  simp only [Aperture.PRA.Equations.zero,Aperture.PRA.Equations.proj,Aperture.PRA.push,Fin.cases_zero,Fin.cases_succ,
    show (1:Fin 2)=Fin.succ 0 by rfl]
  rw [Aperture.PRA.O,succExact,zeroExact]

/-- Literal source Stock proof for every fixed cut of grade-zero
cost labels over the ordinary numerical support order. The actual
canonical leaf order embeds strictly into this safe prefix superset. -/
theorem naturalCutStock (N k : Nat) (hk : 2≤k) :
    ∃ q : Pf,infer (Ctx.empty k) q=some ⟨[],[WO (formula (naturalCutPR N))]⟩ := by
  apply noBadStock hk
  intro M
  let B : Base := ⟨k,hk,M⟩
  have h:=exactGradeZeroCutSource (B:=B) N (fun _ t u=>seenLt t u) (natNoBad B)
    naturalLinear costNaturalPR Z (naturalExact Z)
  exact NoBad.mono h (fun a b h=>(naturalCutExact N a b).mp h)

#print axioms naturalCutStock
end
end FiniteOrderAnalysis.HenkinCostAccessibility

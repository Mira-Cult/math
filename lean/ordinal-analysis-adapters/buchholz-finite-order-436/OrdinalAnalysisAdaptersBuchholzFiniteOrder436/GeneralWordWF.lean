import OrdinalAnalysisAdaptersBuchholzFiniteOrder436.GeneralHenkinFrame
import OrdinalAnalysisAdaptersBuchholzMathlib436.GeneralIndexDefs

/-! Literal object Z₂ theorem for the actual PR presentation of the
ordinary generalized ω-index Buchholz countable order. The ν-fixedpoint
preservation, all structural checks and the numerical padding transfer
are proved in arbitrary named Henkin models of the original Stock
calculus; the final endpoint uses the source completeness theorem. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
open scoped Classical
namespace ClassicalBuchholz.GeneralObject
open Z3Source Z3Source.Diagram
open Aperture.Bridge Aperture.Formula Aperture.Names Aperture.Names.Mixed
open Aperture.Names.Mixed.Numerics
open FiniteOrderAnalysis.HenkinPRAModel
open FiniteOrderAnalysis.HenkinOrderClosure FiniteOrderAnalysis.HenkinNumericRecursion
open FiniteOrderAnalysis.HenkinOrderProduct FiniteOrderAnalysis.HenkinDefinableOrders
open FiniteOrderAnalysis.HenkinCollapseWellFounded FiniteOrderAnalysis.HenkinExponentOrder
open ClassicalBuchholz.GeneralNumeric.ModelSyntax
open ClassicalBuchholz.GeneralObject.Compare ClassicalBuchholz.GeneralObject.Generators
open ClassicalBuchholz.GeneralObject.Legality ClassicalBuchholz.GeneralObject.Exposure
open ClassicalBuchholz.GeneralObject.Words ClassicalBuchholz.GeneralObject.Frame
open scoped Aperture.PRA.Packed
noncomputable section
variable {B : Base} [TagInput (Q B)] [TagLaws B]

theorem allWordWF (B : Base) [TagInput (Q B)] [TagLaws B] : NoBad B (Restrict Legal Less) := by
  have wf := principalWF B
  let W := wordSpec (B:=B) (P:=PLegal) plSeen
  have wt : NoBad B (Guard W (fun _=>True)) :=
    exponentNoBad W (restrictVisible plSeen pbSeen) wf
      (fun a b c h g=>⟨h.1,g.2.1,pTrans h.2.2 g.2.2⟩)
      (fun a b h g=>pIrrefl _ (pTrans h.2.2 g.2.2))
  rintro ⟨A,⟨x,hx⟩,step⟩
  have mv : VisibleMap B flatten := fun _ t=>Term.one flattenPR t
  obtain ⟨C,hC⟩ := (unaryPredicate (mapImageVisible A (keep:=fun _=>True) (trueVisible B) mv)).comprehension B.enough
  have cv (w : Q B) : Mem B C w ↔ mapImage B A (fun _=>True) flatten w :=
    by simpa only [Mem,lit_raw] using hC (raw w)
  apply wt
  refine ⟨C,⟨flatten x,(cv _).mpr ⟨x,hx,trivial,rfl⟩⟩,?_⟩
  intro w hw
  obtain ⟨p,hp,_,rfl⟩ := (cv w).mp hw
  obtain ⟨q,hq,hqP,hpP,hqp⟩ := step p hp
  have gg (t : Q B) (h : Legal t) : Good PLegal (flatten t) := by
    unfold Good
    rw [flattenRoundtrip]
    exact ⟨h,fun r er=>(exLegal t 0 r h er).1⟩
  have gq := gg q hqP
  have gp := gg p hpP
  refine ⟨flatten q,(cv _).mpr ⟨q,hq,trivial,rfl⟩,gq,gp,trivial,trivial,gq,gp,?_⟩
  rw [flattenRoundtrip,flattenRoundtrip]
  exact hqp

#print axioms allWordWF
end
end ClassicalBuchholz.GeneralObject

import OrdinalAnalysisAdaptersBuchholzFiniteOrder436.HenkinCostFollow
import FiniteOrderCollapsing.PRA.LazyPRAModelWords
set_option autoImplicit false
open scoped Classical
namespace FiniteOrderAnalysis.HenkinCostAccessibility
open Z3Source Z3Source.Diagram
open Aperture.Bridge Aperture.Formula Aperture.Names Aperture.Names.Mixed
open Aperture.Names.Mixed.Numerics
open FiniteOrderAnalysis.HenkinDefinableOrders FiniteOrderAnalysis.HenkinOrderProduct
open FiniteOrderAnalysis.HenkinNumericRecursion FiniteOrderAnalysis.HenkinPRAModel
open FiniteOrderAnalysis.HenkinOrderClosure FiniteOrderAnalysis.HenkinWordOrder
open ClassicalBuchholz.FullObject.Compare
open ClassicalBuchholz.FullObject.Words (packedPush)
open FiniteTrace.LazyNumeric
open Aperture.PRA.Packed Aperture.PRA.Packed.Rows
open Aperture.PRA (Z)
noncomputable section
variable {B : Base}

theorem catParity : ∀ p q : Q B,appendM p q=cat p q := by
  apply strongInduction
  · apply unaryPredicate
    intro Y a p hr tp
    apply allQ
    let q:=Term.here B a
    exact same (Term.two appendPR tp.old q) (Term.cat (hr.next .nat) tp.old q)
  · intro p ih q
    rcases word p with he|⟨a,t,rfl⟩
    · subst p;rw [←zeroExact B,appendNilM,zeroExact B,cat_zero]
    · rw [←packedPush,appendConsM,ih t (tail_lt _ _)];simp only [packedPush,cat_push]

theorem widthParitySource : ∀ p : Q B,width p=length p := by
  apply strongInduction
  · apply unaryPredicate
    intro Y a p hr tp
    exact same (Term.one widthCode tp) (Term.one lengthCode tp)
  · intro p ih
    rcases word p with he|⟨a,t,rfl⟩
    · subst p;rw [←zeroExact B,widthNil,zeroExact B,lengthZero]
    · rw [←packedPush,widthCons,ih t (tail_lt _ _),packedPush,lengthPush,succExact]
#print axioms catParity
#print axioms widthParitySource
end
end FiniteOrderAnalysis.HenkinCostAccessibility

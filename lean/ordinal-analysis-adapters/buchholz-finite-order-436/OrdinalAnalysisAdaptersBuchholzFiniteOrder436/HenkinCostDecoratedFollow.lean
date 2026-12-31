import OrdinalAnalysisAdaptersBuchholzFiniteOrder436.HenkinCostFollow
import FiniteOrderCollapsing.PRA.CostStepDeterministic
import FiniteOrderCollapsing.PRA.LazyPRAModelMap
set_option autoImplicit false
set_option linter.unusedSimpArgs false
open scoped Classical
namespace FiniteTrace.LazyNumeric
open Aperture.Bridge Aperture.Code Aperture.PRA Aperture.PRA.Packed Aperture.PRA.Packed.Rows
attribute [local instance] Classical.propDecidable
noncomputable section
variable {M : Type} [Ops M] [Model M]

/-- For a fixed tag, its numerical payload is its child index; for a
family tag, the child index is exactly the length of the support word.
The receipt is carried without change. -/
def eraseDecoratedPR : PR 1 :=
  let a : PR 1 := .proj 0
  mkPR 0 [chooseZero (field 0 a) (field 1 a) (one widthCode (field 1 a)),field 2 a]

def eraseIndexM (a : M) := if fieldM 0 a=Z then fieldM 1 a else width (fieldM 1 a)
theorem eraseDecoratedE (a : M) : at1 eraseDecoratedPR a=nodeM 0 [eraseIndexM a,fieldM 2 a] := by
  unfold at1 eraseDecoratedPR eraseIndexM
  simp only [mkPRE,List.map_cons,List.map_nil,chooseE,condIf,fieldE',Equations.proj,Aperture.PRA.push,Fin.cases_zero,oneE]
  rfl

def decoratedFollowM (c p : M) := followM c (mapM eraseDecoratedPR p)
theorem decoratedFollowNilM (c : M) : decoratedFollowM c Z=c := by
  rw [decoratedFollowM,mapNilM,followNilM]

theorem decoratedFollowConsM (c a p : M) :
    decoratedFollowM c (consN a p)=decoratedFollowM (if c=Z then Z else nextM (P c) (eraseIndexM a) (fieldM 2 a)) p := by
  rw [decoratedFollowM,mapConsM,followConsM,followItemE,eraseDecoratedE]
  simp only [fieldNodeListM,List.getElem?_cons_zero,List.getElem?_cons_succ,Option.getD_some]
  rfl

theorem decoratedFollowAppendM (c p q : M) :
    decoratedFollowM c (appendM p q)=decoratedFollowM (decoratedFollowM c p) q := by
  unfold decoratedFollowM
  rw [mapAppendM,followAppendM]
#print axioms decoratedFollowConsM
end
end FiniteTrace.LazyNumeric

namespace FiniteOrderAnalysis.HenkinCostAccessibility
open Z3Source Z3Source.Diagram
open Aperture.Bridge Aperture.Formula Aperture.Names Aperture.Names.Mixed
open Aperture.Names.Mixed.Numerics
open FiniteOrderAnalysis.HenkinDefinableOrders FiniteOrderAnalysis.HenkinOrderProduct
open FiniteOrderAnalysis.HenkinNumericRecursion FiniteOrderAnalysis.HenkinPRAModel
open FiniteOrderAnalysis.HenkinWordOrder FiniteOrderAnalysis.HenkinOrderClosure
open FiniteOrderAnalysis.HenkinReachability FiniteOrderAnalysis.HenkinRootAccessibility
open FiniteTrace.LazyNumeric
open Aperture.PRA.Packed Aperture.PRA.Packed.Rows
open Aperture.PRA (Z)
noncomputable section
variable {B : Base}
theorem decoratedFollowSeen {Y : Type} {a : Y→Assign.Map} {c p : Y→Q B}
    (tc : Term a c) (tp : Term a p) : Term a (fun y=>decoratedFollowM (c y) (p y)) :=
  followSeen tc (Term.one (mapAllPR eraseDecoratedPR) tp)

theorem decoratedFollowReach {p c d : Q B}
    (h : decoratedFollowM (Aperture.PRA.S c) p=Aperture.PRA.S d) :
    Reach B Child c d := followReachSource _ _ _ h

theorem decoratedFollowZero (p : Q B) : decoratedFollowM Z p=Z := followZeroSource _
#print axioms decoratedFollowSeen
#print axioms decoratedFollowReach
end
end FiniteOrderAnalysis.HenkinCostAccessibility

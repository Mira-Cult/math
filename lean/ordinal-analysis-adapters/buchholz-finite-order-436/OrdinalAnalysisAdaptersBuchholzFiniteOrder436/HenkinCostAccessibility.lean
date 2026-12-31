import FiniteOrderAnalysis.HenkinRootAccessibility
import OrdinalAnalysisAdaptersBuchholzFiniteOrder436.HenkinPRAModel
import FiniteOrderCollapsing.PRA.CostStepCases
set_option autoImplicit false
set_option linter.unusedSimpArgs false
open scoped Classical
namespace FiniteOrderAnalysis.HenkinCostAccessibility
open Z3Source Z3Source.Diagram
open Aperture.Bridge Aperture.Formula Aperture.Names Aperture.Names.Mixed
open Aperture.Names.Mixed.Numerics
open FiniteOrderAnalysis.HenkinDefinableOrders FiniteOrderAnalysis.HenkinOrderProduct
open FiniteOrderAnalysis.HenkinNumericRecursion FiniteOrderAnalysis.HenkinRootAccessibility
open FiniteOrderAnalysis.HenkinPRAModel
open FiniteTrace.LazyNumeric
noncomputable section
variable {B : Base}

/-- The actual internal PR receipt checker, interpreted in the
original Henkin number quotient rather than standard Nat. -/
def Child (c d : Q B) : Prop :=
  ∃ i r,nextM c i r=Aperture.PRA.S d

theorem childVisible : BinaryVisible B (Child (B:=B)) := by
  intro Y a c d hr tc td
  apply someQ
  apply someQ
  let hs:=((hr.next .nat).next .nat)
  let ti:=Term.here B a |>.old (s:=.nat)
  let tr:=Term.here B (ext .nat a)
  have p : Term (ext .nat (ext .nat a)) (fun y=>nextM (c y.2.2) (Aperture.Names.Mixed.Numerics.lit B y.2.1)
      (Aperture.Names.Mixed.Numerics.lit B y.1)) := by
    unfold nextM Aperture.PRA.at3
    apply Term.application
    intro i
    cases i using Fin.cases with
    | zero=>exact tc.old.old
    | succ i=>
      cases i using Fin.cases with
      | zero=>exact ti
      | succ i=>
        cases i using Fin.cases with
        | zero=>exact tr
        | succ i=>exact Fin.elim0 i
  have q : Term (ext .nat (ext .nat a)) (fun y=>Aperture.PRA.S (d y.2.2)) := by
    unfold Aperture.PRA.S
    apply Term.application
    intro i
    cases i using Fin.cases with
    | zero=>exact td.old.old
    | succ i=>exact Fin.elim0 i
  exact same p q

def CostGood (c : Q B) : Prop := Good Child c

theorem costGoodVisible : UnaryVisible B (CostGood (B:=B)) :=
  goodVisible childVisible

theorem costGoodOfChildren (c : Q B) (h : ∀ d,Child c d→CostGood d) : CostGood c :=
  goodOfChildren childVisible c h

open Aperture.PRA.Packed.Rows
open Aperture.PRA.Packed
open Aperture.PRA (Z)

theorem oneGood : CostGood (B:=B) (nodeM 0 []) := by
  apply goodTerminal childVisible
  rintro d ⟨i,r,h⟩
  rw [oneNoChildM] at h
  exact Aperture.PRA.Equations.nz _ h.symm

theorem evalLeafGood (e env : Q B) (h : fieldM 0 e≠Aperture.PRA.lit 2) :
    CostGood (nodeM 2 [e,env]) := by
  apply goodTerminal childVisible
  rintro d ⟨i,r,hd⟩
  rw [evalLeafNoChildM _ _ _ _ h] at hd
  exact Aperture.PRA.Equations.nz _ hd.symm

theorem rootGood (e : Q B) (h : CostGood (nodeM 2 [e,Z])) :
    CostGood (rootCostM e) := by
  apply costGoodOfChildren
  rintro d ⟨i,r,hd⟩
  rcases rootChildCasesM hd with rfl|rfl
  · exact oneGood
  · exact h

theorem evalAppGood (f x env : Q B)
    (hf : CostGood (nodeM 2 [f,env])) (hx : CostGood (nodeM 2 [x,env]))
    (hc : CostGood (nodeM 3 [nodeM 1 [f,env],nodeM 1 [x,env]])) :
    CostGood (nodeM 2 [nodeM 2 [f,x],env]) := by
  apply costGoodOfChildren
  rintro d ⟨i,r,hd⟩
  rcases evalAppChildCasesM hd with rfl|rfl|rfl|rfl
  · exact oneGood
  · exact hc
  · exact hx
  · exact hf

theorem familyGood (f x : Q B)
    (h : ∀ i,CostGood (nodeM 3 [nodeM 5 [f,i],nodeM 0 [x]])) :
    CostGood (nodeM 4 [f,x]) := by
  apply costGoodOfChildren
  rintro d ⟨i,r,hd⟩
  exact (familyChildCasesM hd).symm ▸ h i

theorem callGood (fd xd f x rf rx : Q B)
    (hf : verifyM rf fd=Aperture.PRA.S f) (hx : verifyM rx xd=Aperture.PRA.S x)
    (h : ∀ i d,callChildM f x i=Aperture.PRA.S d→CostGood d) :
    CostGood (nodeM 3 [fd,xd]) := by
  apply costGoodOfChildren
  rintro d ⟨i,r,hd⟩
  exact h i d (callChildCasesM hf hx hd)

#print axioms costGoodVisible
#print axioms rootGood
#print axioms evalAppGood
#print axioms familyGood
#print axioms callGood
end
end FiniteOrderAnalysis.HenkinCostAccessibility

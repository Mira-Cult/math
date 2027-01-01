import OpenTraversalModelView
import OpenTraversalModelFields
import OpenTraversalRelativeRules

/-! The source-visible relative point carrier uses actual-value relabels
of accepted open positions. Unused roster coordinates are allowed in
child witnesses; full support is imposed at the outer canonical label. -/
set_option autoImplicit false
set_option maxHeartbeats 400000
open scoped Classical
namespace NativeLongAsk.OrderSemantic.OpenAggregate.ModelTraversal
open NativeLongAsk.OrderSemantic.OpenAggregate.ModelBH
open NativeLongAsk.OrderSemantic.TraversalPosition
open NativeLongAsk.OrderSemantic.TraversalPath NativeLongAsk.OrderSemantic.ModelAddress
open NativeLongAsk.FinitePlan.Numeric
open Aperture.Bridge Aperture.Code Aperture.PRA
open Z3Source Z3Source.Diagram
open Aperture.Formula Aperture.Names Aperture.Names.Mixed Aperture.Names.Mixed.Numerics
open FiniteOrderAnalysis.HenkinDefinableOrders FiniteOrderAnalysis.HenkinNumericRecursion
open FiniteOrderAnalysis.HenkinOrderProduct
noncomputable section
variable {B : Base}
attribute [local irreducible] relabelM openValidReceipt

def Sorted (w : Q B) : Prop :=
  ∀ i,i<ₚ Packed.Rows.width w→∀ j,j<ₚ Packed.Rows.width w→i<ₚ j→
    lessM (Packed.Rows.slot i w) (Packed.Rows.slot j w)=O

def Roster (A : Q B→Prop) (w : Q B) : Prop :=
  Sorted w∧∀ i,i<ₚ Packed.Rows.width w→A (Packed.Rows.slot i w)

def RelPoint (A : Q B→Prop) (q a : Q B) : Prop :=
  ∃ w v, Roster A w∧Valid (Packed.Rows.width w) q v∧relabelM v w=a

def RelFamily (A : Q B→Prop) (q a b : Q B) : Prop :=
  RelPoint A q a∧RelPoint A q b∧relativeM bhComparePR a b≠Z

def RelChildAt (A : Q B→Prop) (q arity index a : Q B) : Prop :=
  ∃ p,Child q arity index p∧RelPoint A (childTarget q p) a

theorem relChild {A : Q B→Prop} {w q arity index v : Q B}
    (hr : Roster A w) (h : ChildAt (Packed.Rows.width w) q arity index v) :
    RelChildAt A q arity index (relabelM v w) := by
  obtain ⟨p,hp,hv⟩:=h
  exact ⟨p,hp,w,v,hr,hv,rfl⟩

inductive RelView (A : Q B→Prop) (q a : Q B) : Q B→Prop where
  | unit : a=Z→RelView A q a (Aperture.PRA.lit 1)
  | sumLeft (u : Q B) : a=mkAddress Z u→RelChildAt A q (Aperture.PRA.lit 2) Z u→RelView A q a (Aperture.PRA.lit 2)
  | sumRight (u : Q B) : a=mkAddress O u→RelChildAt A q (Aperture.PRA.lit 2) O u→RelView A q a (Aperture.PRA.lit 2)
  | product (u v : Q B) : a=mkBinaryAddress (Aperture.PRA.lit 2) u v→
      RelChildAt A q (Aperture.PRA.lit 2) O u→RelChildAt A q (Aperture.PRA.lit 2) Z v→RelView A q a (Aperture.PRA.lit 3)
  | expNil : a=expNil→(∃ p,Child q O Z p)→RelView A q a (Aperture.PRA.lit 4)
  | expCons (u v : Q B) : a=mkBinaryAddress (Aperture.PRA.lit 4) u v→
      RelChildAt A q O Z u→RelPoint A q v→RelView A q a (Aperture.PRA.lit 4)
  | indexed (i u : Q B) : a=mkBinaryAddress (Aperture.PRA.lit 5) i u→parity i=O→
      RelChildAt A q (Aperture.PRA.lit 2) (half i) u→RelView A q a (Aperture.PRA.lit 5)
  | atom (x : Q B) : a=mkBinaryAddress (Aperture.PRA.lit 5) (dbl x) Z→A x→RelView A q a (Aperture.PRA.lit 6)

theorem relPointView {A : Q B→Prop} {q a o : Q B} (h : RelPoint A q a) (ho : OpenTag q o) :
    RelView A q a (Aperture.PRA.F o) := by
  obtain ⟨w,v,hr,hv,rfl⟩:=h
  have view:=positionViewAt hv ho
  generalize eqTag:Aperture.PRA.F o=t at view ⊢
  cases view with
  | unit e => exact .unit (e ▸ relabelUnit w)
  | sumLeft nz t h =>
    exact .sumLeft _ (relabelLeft nz t) (relChild hr h)
  | sumRight nz t h =>
    exact .sumRight _ (relabelRight nz t) (relChild hr h)
  | product nz t h k =>
    exact .product _ _ (relabelProduct nz t) (relChild hr h) (relChild hr k)
  | expNil e h =>
    have nz : v≠Z := by rw [e];exact Equations.nz _
    have tv : ModelAddress.tag v=Aperture.PRA.lit 3 := by
      rw [e];unfold expNil ModelAddress.tag;rw [predS,fstPair]
    exact .expNil ((relabelExpNil nz tv).trans e) h
  | expCons nz t h k ex =>
    exact .expCons _ _ (relabelExpCons nz t) (relChild hr h) ⟨w,child1 v,hr,k,rfl⟩
  | indexed nz t pa h =>
    exact .indexed _ _ (relabelIndexed nz t pa) pa (relChild hr h)
  | atom nz t pa zz lt =>
    exact .atom _ (relabelAtom nz t pa zz) (hr.2 _ ((praLtBridge _ _).mpr lt))

#print axioms relPointView
end
end NativeLongAsk.OrderSemantic.OpenAggregate.ModelTraversal

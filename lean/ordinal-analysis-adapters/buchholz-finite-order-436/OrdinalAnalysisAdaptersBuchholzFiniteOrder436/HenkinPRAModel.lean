import FiniteOrderAnalysis.Internal.ApertureDiagramPredicate
import PRALogic.Model

/-! The original arbitrary finite-order arithmetic Henkin number
quotient is an actual model of the reusable primitive recursive
arithmetic vocabulary. QF induction is obtained from the displayed
source-formula witness, never from an external predicate. -/
set_option autoImplicit false
namespace FiniteOrderAnalysis.HenkinPRAModel
open Z3Source Z3Source.Diagram
open Aperture.Bridge Aperture.Formula Aperture.Names Aperture.Names.Mixed
open Aperture.Names.Mixed.Numerics
noncomputable section

instance ops (B : Base) : Aperture.PRA.Ops (Q B) :=
  ⟨fun p a=>Numerics.eval B p a⟩

theorem zeroExact (B : Base) : (Aperture.PRA.Z : Q B)=0 := evZero _
theorem succExact (B : Base) (x : Q B) : Aperture.PRA.S x=Numerics.S x := by
  change Numerics.eval B PR.succ (Aperture.PRA.push x Fin.elim0)=_
  rw [evSucc]
  rfl

theorem termVisible {B : Base} {f : Q B→Q B} (h : Aperture.PRA.Term f)
    {Y : Type} {a : Y→Assign.Map} {x : Y→Q B} (hr : Rich a) (xt : Term a x) :
    Term a (fun y=>f (x y)) := by
  induction h with
  | arg => exact xt
  | par c => exact Term.fixed hr c
  | call p h ih =>
    apply Term.application p
    exact ih

theorem qfVisible {B : Base} {P : Q B→Prop} (h : Aperture.PRA.QF P)
    {Y : Type} {a : Y→Assign.Map} {x : Y→Q B} (hr : Rich a) (xt : Term a x) :
    Form B.table a (fun y=>P (x y)) := by
  induction h with
  | eq ha hb => exact same (termVisible ha hr xt) (termVisible hb hr xt)
  | bot => exact (same xt xt).neg.iffOf (fun _=>⟨fun h=>h rfl,False.elim⟩)
  | imp hp hq ihp ihq => exact Form.arr ihp ihq
  | conj hp hq ihp ihq => exact Form.conj ihp ihq
  | disj hp hq ihp ihq => exact Form.disj ihp ihq

instance model (B : Base) : Aperture.PRA.Model (Q B) where
  nz x := by rw [succExact,zeroExact]; exact S_ne_zero x
  inj x y h := by rw [succExact,succExact] at h; exact S_inj.mp h
  zero xs := by change Numerics.eval B .zero xs=Aperture.PRA.Z; rw [evZero,zeroExact]
  proj i xs := evProj i xs
  comp f g xs := evComp f g xs
  recZ b r xs := by
    change Numerics.eval B (.recN b r) (addArg Aperture.PRA.Z xs)=Numerics.eval B b xs
    rw [zeroExact,evBase]
  recS b r x xs := by
    change Numerics.eval B (.recN b r) (addArg (Aperture.PRA.S x) xs)=
      Numerics.eval B r (addArg (Numerics.eval B (.recN b r) (addArg x xs)) (addArg x xs))
    rw [succExact,evStep]
  induction p h b s := by
    rw [zeroExact] at b
    have hs (x : Q B) (hx : p x) : p (Numerics.S x) := succExact B x ▸ s x hx
    exact inductionQ (qfVisible h (root.next .nat) (Term.here B base)) b hs

#print axioms model
end
end FiniteOrderAnalysis.HenkinPRAModel

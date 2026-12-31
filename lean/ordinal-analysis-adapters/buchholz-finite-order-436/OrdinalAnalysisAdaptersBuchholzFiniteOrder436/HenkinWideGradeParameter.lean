import OrdinalAnalysisAdaptersBuchholzFiniteOrder436.HenkinIndexedParameter
import OrdinalAnalysisAdaptersBuchholzFiniteOrder436.HenkinWideClockPolicy
set_option autoImplicit false
open scoped Classical
namespace FiniteOrderAnalysis.HenkinRelativeWordOrder
open Z3Source Z3Source.Diagram
open Aperture.Bridge Aperture.Formula Aperture.Names Aperture.Names.Mixed
open Aperture.Names.Mixed.Numerics
open FiniteOrderAnalysis.HenkinDefinableOrders HenkinCollapseWellFounded
open FiniteOrderAnalysis.HenkinNumericRecursion HenkinOrderProduct
open FiniteOrderAnalysis.HenkinDecoratedWords
open FiniteOrderAnalysis.HenkinWordOrder
noncomputable section
variable {B : Base}

def wideHistoryFiber (M : Membership B) (D : DigitMap B) (g : Nat) (bound : g+3≤B.level) (d : Q B) : Parameter B :=
  History.parameter M D (widePolicy g d bound)

def widePayloadFiber (M : Membership B) (D : DigitMap B) (g : Nat) (bound : g+3≤B.level) (d : Q B) : Parameter B :=
  PrefixSum.parameter (wideHistoryFiber M D g bound d) (Parameter.empty B)

theorem wideHistoryValidSeen (M : Membership B) (D : DigitMap B) (g : Nat) (bound : g+3≤B.level)
    {Y : Type} {e : Y→Assign.Map} {H : Y→Nat} {d w : Y→Q B}
    (hr : Rich e) (h : Atom e .real H) (dt : Term e d) (wt : Term e w) :
    Form B.table e (fun y=>(wideHistoryFiber M D g bound (d y)).valid (H y) (w y)) := by
  change Form B.table e (fun y=>(∀ a,M.has (w y) a→increasing (H y) a)∧
    ∃ v,D.val (w y) v∧Glass.valid g (push (d y) v))
  apply Form.conj
  · apply allQ
    let a:=Term.here B e
    let hr':=hr.next .nat
    exact Form.arr (M.visible hr' wt.old a) (increasingSeen hr' h.old a)
  · apply someQ
    let v:=Term.here B e
    let hr':=hr.next .nat
    exact Form.conj (D.visible hr' wt.old v) (widePolicyVisible g hr' dt.old v)

theorem widePayloadValidSeen (M : Membership B) (D : DigitMap B) (g : Nat) (bound : g+3≤B.level)
    {Y : Type} {e : Y→Assign.Map} {H : Y→Nat} {d w : Y→Q B}
    (hr : Rich e) (h : Atom e .real H) (dt : Term e d) (wt : Term e w) :
    Form B.table e (fun y=>(widePayloadFiber M D g bound (d y)).valid (H y) (w y)) := by
  let i:=leftVisible hr wt
  let v:=rightVisible hr wt
  exact Form.disj (Form.conj (same i (Term.fixed hr 0)) (wideHistoryValidSeen M D g bound hr h dt v))
    (Form.disj (Form.conj (same i (Term.fixed hr (S 0))) (same v (Term.fixed hr 0)))
      (Form.conj (same i (Term.fixed hr (S (S 0)))) ((same v v).neg.iffOf (fun _=>by simp [Parameter.empty,Parameter.numeric]))))

def wideFamily (M : Membership B) (D : DigitMap B) (g : Nat) (bound : g+3≤B.level) : VisibleParameterFamily B where
  fiber:=widePayloadFiber M D g bound
  supportSeen:=by
    intro Y e d a t hr dt at' tt
    change Form B.table e (fun y=>(left (t y)=0∧History.support M (a y) (right (t y)))∨
      (left (t y)=S (S 0)∧False))
    let v:=rightVisible hr tt
    exact Form.disj (Form.conj (same (leftVisible hr tt) (Term.fixed hr 0)) (History.supportSeen M hr at' v))
      (Form.conj (same (leftVisible hr tt) (Term.fixed hr (S (S 0)))) ((same v v).neg.iffOf (fun _=>by simp)))
  validSeen:=widePayloadValidSeen M D g bound
  beforeSeen:=by
    intro Y e d a b H hr h dt at' bt
    change Form B.table e (fun y=>left (a y)<left (b y)∨left (a y)=left (b y)∧
      ((left (a y)=0∧historyBefore (H y) (right (a y)) (right (b y)))∨
       (left (a y)=S (S 0)∧right (a y)<right (b y))))
    let i:=leftVisible hr at'
    let j:=leftVisible hr bt
    let a:=rightVisible hr at'
    let b:=rightVisible hr bt
    exact Form.disj (seenLt i j) (Form.conj (same i j)
      (Form.disj (Form.conj (same i (Term.fixed hr 0)) (historySeen hr h a b))
        (Form.conj (same i (Term.fixed hr (S (S 0)))) (seenLt a b))))

def wideMembership (B : Base) : Membership B := Classical.choice (membershipExists (B:=B))
def wideDigits (B : Base) : DigitMap B := Classical.choice (digitExists (B:=B))
def wideGradeParameter (g : Nat) (bound : g+3≤B.level) : Parameter B :=
  Parameter.sum (Parameter.omega B) ((wideFamily (wideMembership B) (wideDigits B) g bound).parameter)

theorem wideCombinedWF (T : ExposureTables B) (K : (boundSpec B).Scan) (E : (extSpec B).Scan)
    (g : Nat) (bound : g+3≤B.level) :
    ∃ R : ((PrefixSum.parameter (uParameter T K E) (wideGradeParameter g bound)).evaluator).Bank,
      NoBad B (Restrict R.carrier R.less) :=
  prefixedBankWF T K E (wideGradeParameter g bound)

#print axioms wideCombinedWF
#print axioms wideFamily
end
end FiniteOrderAnalysis.HenkinRelativeWordOrder


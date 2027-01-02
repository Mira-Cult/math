import OrdinalAnalysisAdaptersAggregate436.EquationalAddressReceipts
import OrdinalAnalysisAdaptersAggregate436.EquationalWellOrderPower
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false
namespace NativeLongAsk.EquationalOrders
open NativeLongAsk

/-- The actual raw finite self-application expression, without any
typed formation filter. It is not a recursive declaration in Lean. -/
def loopBody:Ty:=plus (indexedSum (.lam .star (.app (.var 1) (.var 1)))) one
def loopFunction:Ty:=.lam .star loopBody
def loopExpr:Ty:=.app loopFunction loopFunction
def loopFamily:Ty:=.lam .star loopExpr

def loopEquation:EqReceipt:=.edge (.beta .star loopBody loopFunction)

theorem loopEquationEnds:
    loopEquation.read=some (loopExpr,plus (indexedSum loopFamily) one):=by rfl

theorem loopEquationSound:TyEq loopExpr (plus (indexedSum loopFamily) one):=
  loopEquation.sound loopEquationEnds

def loopArgumentEquation (n:Nat):EqReceipt:=.edge (.beta .star loopExpr (num n))

theorem loopArgumentEnds (n:Nat):
    (loopArgumentEquation n).read=some (.app loopFamily (num n),loopExpr):=by
  rfl

def loopPos : Nat→Position
  | 0=>.right .unit
  | n+1=>.left (.index 0 (loopPos n))

theorem loopPosValid (P:Nat→Nat→Prop)(R:Nat→Nat→Nat→Prop)(n:Nat):
    Valid P R loopExpr (loopPos n):=by
  induction n with
  | zero=>exact .right loopEquationSound (.unit (.refl _))
  | succ n ih=>
    exact .left loopEquationSound (.index (.refl _)
      ((validEq ((loopArgumentEquation 0).sound (loopArgumentEnds 0))).mpr ih))

theorem loopPosBefore (R:Nat→Nat→Nat→Prop)(n:Nat):
    Before R (loopPos (n+1)) (loopPos n):=by
  induction n with
  | zero=>exact .across
  | succ n ih=>exact .left (.indexP ih)

/-- Every member of the descending sequence has a finite honest receipt
in the actual checker, not a postulated infinite equation proof. -/
def loopReceiptFrom (r:EqReceipt):Nat→AddressReceipt
  | 0=>.right (indexedSum loopFamily) one (.trans r loopEquation) (.unit (.refl one))
  | n+1=>.left (indexedSum loopFamily) one (.trans r loopEquation)
      (.index loopFamily 0 (.refl (indexedSum loopFamily)) (loopReceiptFrom (loopArgumentEquation 0) n))

def loopReceipt (n:Nat):AddressReceipt:=loopReceiptFrom (.refl loopExpr) n

theorem loopReceiptFromReads (p:Nat→Nat→Bool)(r:Nat→Nat→Nat→Bool)
    (n:Nat)(s:Ty)(eq:EqReceipt)(h:eq.read=some (s,loopExpr)):
    (loopReceiptFrom eq n).read p r s=some (loopPos n):=by
  induction n generalizing s eq with
  | zero=>
    have htrans:(EqReceipt.trans eq loopEquation).read=some (s,plus (indexedSum loopFamily) one):=by
      simp [EqReceipt.read,h,loopEquationEnds]
    have ok:(EqReceipt.trans eq loopEquation).accept s (plus (indexedSum loopFamily) one)=true:=by
      simp [EqReceipt.accept,htrans]
    simp only [loopReceiptFrom,loopPos,AddressReceipt.read,ok,ite_true]
    rfl
  | succ n ih=>
    have htrans:(EqReceipt.trans eq loopEquation).read=some (s,plus (indexedSum loopFamily) one):=by
      simp [EqReceipt.read,h,loopEquationEnds]
    have ok:(EqReceipt.trans eq loopEquation).accept s (plus (indexedSum loopFamily) one)=true:=by
      simp [EqReceipt.accept,htrans]
    simp only [loopReceiptFrom,loopPos,AddressReceipt.read,ok,ite_true]
    have hidx:(EqReceipt.refl (indexedSum loopFamily)).accept (indexedSum loopFamily) (indexedSum loopFamily)=true:=by
      simp [EqReceipt.accept,EqReceipt.read]
    simp [hidx,ih _ _ (loopArgumentEnds 0)]

theorem loopReceiptReads (p:Nat→Nat→Bool)(r:Nat→Nat→Nat→Bool)(n:Nat):
    (loopReceipt n).read p r loopExpr=some (loopPos n):=
  loopReceiptFromReads p r n _ _ rfl

theorem loopNotWF (P:Nat→Nat→Prop)(R:Nat→Nat→Nat→Prop):
    ¬WellFounded (domainLT P R loopExpr):=by
  intro w
  have no:∀ x:Domain P R loopExpr,(∃ n,x.val=loopPos n)→False:=by
    intro x
    induction x using w.induction with
    | h x ih=>
      rintro ⟨n,eq⟩
      apply ih ⟨loopPos (n+1),loopPosValid P R _⟩
      · change Before R (loopPos (n+1)) x.val
        rw [eq]
        exact loopPosBefore _ _
      · exact ⟨n+1,rfl⟩
  exact no ⟨loopPos 0,loopPosValid P R _⟩ ⟨0,rfl⟩

theorem loopNotGenerated:¬Generated loopExpr:=by
  intro h
  let P:Nat→Nat→Prop:=fun _ _=>False
  let R:Nat→Nat→Nat→Prop:=fun _ a b=>a<b
  have base:BaseOrders P R := by
    constructor
    · intros;exact Nat.lt_irrefl _
    · intros;exact Nat.lt_trans ‹_› ‹_›
    · intro i ⟨a,ha⟩;exact False.elim ha
    · intro i;exact ⟨fun ⟨_,ha⟩=>False.elim ha⟩
  exact loopNotWF P R (generatedGood base h).wf

#print axioms loopEquationSound
#print axioms loopReceiptReads
#print axioms loopNotWF
#print axioms loopNotGenerated
end NativeLongAsk.EquationalOrders

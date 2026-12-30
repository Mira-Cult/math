import StockModelCutHeader
import StockModelCutPrice
import StockSponsorChargePR

/-! Exact model Cut handoff on a current coded exec.  The original
source compiler supplies the authenticated translated pivot and two
lower child Views; no post-step price is supplied. -/
set_option autoImplicit false
set_option warningAsError true
namespace Aperture.PRA.StockModelCutHandoff
open Bridge Code
open StockWordFields (field_model nth)
open StockModelReturnSym (caseAt)
open StockNextRows (n3 n3_fields withTwo_fields)
open StockStackScore (withTwo)
open StockIndexedUnifiedPRInstruction (runInstrPR)
open StockCutHeaderTyped (headerPR)
open StockModelCutHeader (at5 run_original)
open StockModelCutInstruction (execCut cutClos preserved)
open StockSponsor.Number (chargePR)
open StockLocalPayment (Window)
variable {M : Type} [Ops M] [Model M]

def runCut (current path pivot L R : M) : M :=
  let cap := nth current 3
  at3 runInstrPR (nth current 1) cap
    (at5 headerPR (nth cap 1) path pivot L R)

def captured (c : M) := nth (nth c 3) 2
def issued (c : M) := head (captured c)

def oldPrice (plan store : PR 1) (current L R : M) : M :=
  StockModelCutPrice.sourcePrice (at1 plan L) (at1 plan R) (at1 store (captured current))

def newPrice (plan store : PR 1) (c : M) : M :=
  StockModelCutPrice.destinationPrice (at1 plan (nth (issued c) 3)) (at1 plan (nth c 2))
    (at1 store (tail (captured c)))

theorem exec_charge (C code cap : M) : at1 chargePR (n3 85 C code cap) = O := by
  let v := push (n3 85 C code cap) Fin.elim0
  have v0 : v 0 = n3 85 C code cap := rfl
  have h : nth (eval (.proj 0) v) 0 = lit 85 := by
    rw [Equations.proj,v0,(n3_fields _ _ _ _).1]
  change eval chargePR v = _
  unfold chargePR
  rw [caseAt _ _ _ _ _ _ h,ite_eq_left rfl,StockWordFields.const_model]
  rfl

theorem exact (plan store owner : PR 1) (C active F g path A L R : M)
    (fundedPlan : at1 plan R ≠ Z) :
    let c := n3 85 C active (withTwo 57 F g)
    let d := runCut c path A L R
    nth d 1 = C ∧ at1 owner (nth d 2) = at1 owner R ∧
    at1 owner (nth (issued d) 3) = at1 owner L ∧
    nth (issued d) 4 = withTwo 57 F g ∧ tail (captured d) = g ∧
    Window (at1 chargePR c) (oldPrice plan store c L R) (newPrice plan store d) := by
  let c := n3 85 C active (withTwo 57 F g)
  let d := runCut c path A L R
  let l := at3 StockModelCutRoles.edgePR F path Z
  let r := at3 StockModelCutRoles.edgePR F path O
  have o : d = execCut C (withTwo 57 F g) A l r L R := by
    unfold d runCut c
    rw [(n3_fields 85 C active (withTwo 57 F g)).2.2.2,
      (n3_fields 85 C active (withTwo 57 F g)).2.1]
    dsimp only
    rw [(withTwo_fields 57 F g).2.1,run_original]
  have preserve := preserved C F g A l r L R
  have q1 : nth d 1 = C := by rw [o]; exact preserve.1
  have q2 : nth d 2 = R := by rw [o]; exact preserve.2.1
  have cap : captured d = consN (cutClos A l L (withTwo 57 F g)) g := by
    rw [captured,o]; exact preserve.2.2.2.1
  have left : nth (issued d) 3 = L := by rw [issued,cap,headCons]; exact preserve.2.2.2.2.1
  have lc : nth (issued d) 4 = withTwo 57 F g := by rw [issued,cap,headCons]; exact preserve.2.2.2.2.2
  have tg : tail (captured d) = g := by rw [cap,tailCons]
  have og : captured c = g := by
    unfold captured c
    rw [(n3_fields 85 C active (withTwo 57 F g)).2.2.2,(withTwo_fields 57 F g).2.2]
  change nth d 1 = C ∧ _ ∧ _ ∧ _ ∧ _ ∧ Window (at1 chargePR c) _ _
  refine ⟨q1,congrArg (at1 owner) q2,congrArg (at1 owner) left,lc,tg,?_⟩
  rw [show at1 chargePR c = O from exec_charge _ _ _,oldPrice,newPrice,og,left,q2,tg]
  exact StockModelCutPrice.rule _ _ _ fundedPlan

#print axioms exact
end Aperture.PRA.StockModelCutHandoff

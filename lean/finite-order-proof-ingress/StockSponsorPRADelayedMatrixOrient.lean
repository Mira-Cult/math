import StockSponsorPRADelayedMatrixSlotMap
/-!
**Search terms** · EqSubst | QF invariant | oriented equality | iterated descriptor flips | original read
-/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1600000
namespace StockSponsor.PRA.Delayed.Covariance
open Aperture.PRA
open StockD4NominalSourceLegal (nominalScope cons_iff)
open StockModelOrderedCat (size size_cons size_zero)
open StockPairRaw (cons_eta)
open Numeric
variable {M : Type} [Ops M] [Model M]

open Aperture.Bridge (PR)
open StockIndexedSourcePRScope (formPR formStep natPR termPR testTag compareCoord)
open StockIndexedSourcePRWell (wfPR depthTest depthTestStep)
open StockIndexedUnifiedPRTableAt (appendAt tableAt)
open StockLegacyInitGate (equalEval)
open StockWordFields (const_model)
open StockStackGo (lit_eq)
attribute [local instance] Classical.propDecidable


open Aperture.Code (pair one second inc pred eqIf chooseZero)
open StockIndexedUnifiedPRTable (priorPR)
open StockIndexedSourcePRScope (srcField)
open StockIndexedUnifiedPRPaint (pushPR)
open StockIndexedUnifiedPRPaintThin (constant)
open StockWordFields (push_model)

def orientStep : PR 3 :=
  let d := PR.proj 0
  let x := srcField d 0
  let y := srcField d 1
  let m := priorPR d x (.proj 1)
  let r := one pred m
  let xy := one Aperture.Code.first r
  eqIf d (pushPR (constant 0) (pushPR x (pushPR y .zero)))
    (inc (pair (pair x y) (pair x y)))
    (eqIf d (pushPR (constant 5) (pushPR x .zero))
      (chooseZero m .zero (inc (pair (pair (one second xy) (one Aperture.Code.first xy)) (one second r)))) .zero)

def orient (d : M) := at2 (appendAt orientStep) d Z
def front (w : M) := F (Aperture.PRA.P w)
def origin (w : M) := G (Aperture.PRA.P w)
def turn (w : M) := cond w Z (S (pairN (pairN (G (front w)) (F (front w))) (origin w)))

theorem orient_rec (d : M) :
    let x := fieldM d 1
    let y := fieldM d 2
    orient d = if d = node2M 0 x y then S (pairN (pairN x y) (pairN x y))
      else if d = node1M 5 x then turn (orient x) else Z := by
  intro x y
  unfold orient
  rw [appendAt_eq]
  let g := push d (push (at2 (tableAt orientStep) d Z) (push Z Fin.elim0))
  have g0 : g 0 = d := rfl
  have g1 : g 1 = at2 (tableAt orientStep) d Z := rfl
  change eval orientStep g = _
  simp only [orientStep,equalEval,push_model,const_model,source_field,priorE,pairE,
    incE,Equations.proj,Equations.zero,g0,g1,chooseE,oneE,predE,fE,gE]
  by_cases e : d = Z
  · rw [e]
    simp only [node2M,node1M,consN,Ne.symm (Equations.nz _),ite_false]
  rw [priorM_tableAtM _ _ (fieldM_lt_any e 1)]
  rfl

theorem orient_read (x y : M) :
    orient (node2M 0 x y) = S (pairN (pairN x y) (pairN x y)) := by
  rw [orient_rec,fieldM_node2_1,fieldM_node2_2,ite_eq_left rfl]

theorem orient_flip (d : M) : orient (node1M 5 d) = turn (orient d) := by
  rw [orient_rec,fieldM_node1_1,ite_eq_right,ite_eq_left rfl]
  intro e
  exact lit_ne (a:=5) (b:=0) (by decide)
    (by simpa only [fieldM_node1_0,fieldM_node2_0] using congrArg (fun a => fieldM a 0) e)

def Directed (C s x y d : M) :=
  orient d ≠ Z ∧ front (orient d) = pairN x y ∧
    memM (sPosM (eqAt s (F (origin (orient d))) (G (origin (orient d))))) C = O

variable {C H s x y d : M}

theorem direct (h : memM (sPosM (eqAt s x y)) C = O) :
    Directed C s x y (node2M 0 x y) := by
  simp only [Directed,orient_read,front,origin,predS,fstPair,sndPair]
  exact ⟨Equations.nz _,trivial,h⟩

theorem Directed.flip (h : Directed C s x y d) : Directed C s y x (node1M 5 d) := by
  unfold Directed
  rw [orient_flip,turn,condNZ h.1,h.2.1]
  simp only [fstPair,sndPair,front,origin,predS]
  exact ⟨Equations.nz _,trivial,h.2.2⟩

theorem Directed.weaken (h : Directed C s x y d) (k : Linked.Keeps C H) :
    Directed H s x y d := ⟨h.1,h.2.1,k.mem h.2.2⟩

#print axioms orient_rec
#print axioms Directed.flip
end StockSponsor.PRA.Delayed.Covariance

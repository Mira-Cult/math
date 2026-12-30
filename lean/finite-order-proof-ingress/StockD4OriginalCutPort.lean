import StockD4RootPlanPort
import StockModelRootCutBoundary
import StockModelStaticList2

/-! Actual original Cut source word → d4 Code201 root packet. Its two
deferred operands are emitted at the exact old canonical child addresses.
A provider for those addresses is explicit; this theorem does not license
arbitrary equal-looking child constants. The old counted Thin wrappers are
part of the root price even when both selected physical rows are identity. -/
set_option autoImplicit false
set_option warningAsError true
namespace Aperture.PRA.StockD4OriginalCutPort
open Bridge Code
open StockSponsor.PRA
open StockD4CodeHeader (mk mkPR frame plan instr planPR expandPR)
open StockD4RootPlanPort (retainRoot init)
open StockD4RootRoof (rootPR rootM)
open StockModelRootCutBoundary (cfg pivotCode)
open StockModelStaticList2 (twoSlots)
open StockModelCutSource (cutWord)
open StockWordFields (nth field_model)
open StockIndexedUnifiedPRArithmetic (field)
open StockIndexedSourcePRSupportRoot (supportRoot)
open StockIndexedUnifiedPRPaint (pushPR)
variable {M : Type} [Ops M] [Model M]

def source (slot : Nat) : PR 1 :=
  pair (field (.proj 0) slot) (pair (field (one supportRoot (.proj 0)) 0) .zero)
def quote : PR 1 := pushPR .zero (pushPR (inc .zero) .zero)
def thinIns (F payload : PR 1) : PR 1 := pNode3 0 quote F payload
def thin (F root : PR 1) : PR 1 :=
  mkPR F (pNode1 7 (pNode2 11 quote (field root 2))) (thinIns F root)
def buildIns (childCompiler : PR 1) : PR 1 :=
  let a := one pivotCode (field (.proj 0) 1)
  let l := one childCompiler (source 2)
  let r := one childCompiler (source 3)
  let n := pushPR (pNode1 18 a) rootPR
  let p := pushPR (pNode1 17 a) rootPR
  pNode3 1 a (thin n l) (thin p r)
def boot (childCompiler : PR 1) : PR 1 := init (buildIns childCompiler)

theorem source_exact (p : M) (slot : Nat) :
    at1 (source slot) p = pairN (nth p slot) (pairN (nth (cfg p) 0) Z) := by
  let v := push p Fin.elim0
  have v0 : v 0 = p := rfl
  change eval (source slot) v = _
  unfold source
  rw [pairE,pairE,field_model,field_model,oneE,Equations.proj,v0,Equations.zero]
  rfl

theorem fields (a L R : M) :
    nth (cutWord a L R) 1 = a ∧ nth (cutWord a L R) 2 = L ∧ nth (cutWord a L R) 3 = R := by
  simp [cutWord,StockModelSourceGrammar.vec,StockWordFields.nth,StockWordFields.tailN,headCons,tailCons]

def wrapThin (F c : M) := mk F (thinM twoSlots (plan c)) (node3M 0 twoSlots F c)

theorem thin_eval (f c : PR 1) (p : M) : at1 (thin f c) p = wrapThin (at1 f p) (at1 c p) := by
  let v := push p Fin.elim0
  change eval (thin f c) v = _
  unfold thin thinIns quote
  simp only [StockD4CodeHeader.packed,pNode1E,pNode2E,pNode3E,fieldE,StockSponsor.PRA.pushE,
    incE,Equations.zero]
  rfl

set_option maxHeartbeats 1400000 in
theorem fields_retained (a L R : M) (childCompiler : PR 1) :
    let p := cutWord a L R
    let c := nth (cfg p) 0
    let A := at1 pivotCode a
    let l := at1 childCompiler (pairN L (pairN c Z))
    let r := at1 childCompiler (pairN R (pairN c Z))
    at1 (buildIns childCompiler) p =
      node3M 1 A (wrapThin (consN (sNegM A) rootM) l) (wrapThin (consN (sPosM A) rootM) r) := by
  intro p c A l r
  let v := push p Fin.elim0
  have v0 : v 0 = p := rfl
  have qa : nth p 1 = a := (fields a L R).1
  have ql : nth p 2 = L := (fields a L R).2.1
  have qr : nth p 3 = R := (fields a L R).2.2
  have ap : eval (one pivotCode (field (.proj 0) 1)) v = A := by
    rw [oneE,field_model,Equations.proj,v0,qa]
  have lx : eval (one childCompiler (source 2)) v = l := by
    rw [oneE]
    change at1 childCompiler (at1 (source 2) p) = _
    rw [source_exact,ql]
  have rx : eval (one childCompiler (source 3)) v = r := by
    rw [oneE]
    change at1 childCompiler (at1 (source 3) p) = _
    rw [source_exact,qr]
  have f : eval rootPR v = (rootM : M) := StockD4RootRoof.root_eval p
  change eval (buildIns childCompiler) v = _
  unfold buildIns
  rw [pNode3E,ap]
  have hl : at1 (thin (pushPR (pNode1 18 (one pivotCode (field (.proj 0) 1))) rootPR)
      (one childCompiler (source 2))) p = wrapThin (consN (sNegM A) rootM) l := by
    rw [thin_eval]
    change wrapThin (eval _ v) (eval _ v) = _
    rw [StockSponsor.PRA.pushE,pNode1E,f,ap,lx]
    rfl
  have hr : at1 (thin (pushPR (pNode1 17 (one pivotCode (field (.proj 0) 1))) rootPR)
      (one childCompiler (source 3))) p = wrapThin (consN (sPosM A) rootM) r := by
    rw [thin_eval]
    change wrapThin (eval _ v) (eval _ v) = _
    rw [StockSponsor.PRA.pushE,pNode1E,f,ap,rx]
    rfl
  change node3M 1 A (at1 _ p) (at1 _ p) = _
  rw [hl,hr]

#print axioms source_exact
#print axioms fields_retained
end Aperture.PRA.StockD4OriginalCutPort

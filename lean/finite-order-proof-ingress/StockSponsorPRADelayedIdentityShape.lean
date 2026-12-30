import StockSponsorPRADelayedIdentityAnd

/-!
**Search terms** · formula skeleton | identity provider | closed formula check
-/
set_option autoImplicit false
set_option warningAsError true

namespace StockSponsor.PRA.Delayed
open Aperture.Bridge (PR)
open Aperture.Code (one two inc pair)
open Aperture.PRA
open Aperture.PRA.StockWordFields (push_model tail_model)
open Aperture.PRA.StockPairRaw (cons_eta)
open StockD4CodeHeader (frame instr plan mk okPR and_eval eq_eval)
open StockD4CodeBasic (header sel f p)
open StockD4CodeSigned (vals fields sel_eval)
open StockD4CodeMux (mux chosen select)
open StockIndexedUnifiedPRArithmetic (field matchTag)
open StockIndexedUnifiedPRRawRoles (lenPR)
open StockIndexedUnifiedPRPaint (pushPR)
open StockIndexedUnifiedPRScaffold (tailPR)
open StockIndexedUnifiedPRRawPaint (paintPR)
open StockIndexedUnifiedPRRawRoles (big)
attribute [local instance] Classical.propDecidable
variable {M : Type} [Ops M] [Model M]


open StockD4CodeHeader (instr_mk frame_mk plan_mk)
open StockD4CompanionInvariant (wanted previous)
open StockD4LeafInfer (tagWord firstArg)
open StockSponsor.Static.Occurrence (target inferAt)

namespace Closing
open Static (Rep Branch dispatch readTag)
open Static.Identity (Data eqCase apCase negCase andCase allCase trivialCase)
open Aperture.Code (left right)
set_option maxHeartbeats 700000
open RichGentzen (E Tree Br Line)
open Static (Task Clause)
variable {X : Type} {u : X → Nat}

set_option linter.unusedSimpArgs false
open Static.Identity (atom)
open StockIndexedUnifiedPRTable (priorPR tablePR appendPR)

-- Only the logical spine is inspected by Identity.read. Atomic arguments are opaque.
def shapeStep : PR 2 :=
  let w := PR.proj 0
  let tb := PR.proj 1
  let a := priorPR w (field w 1) tb
  let b := priorPR w (field w 2) tb
  matchTag w 7 (pEq w (pNode0 7))
    (matchTag w 8 (inc .zero) (matchTag w 9 (inc .zero)
    (matchTag w 10 a (matchTag w 11 (pAnd a b) (matchTag w 12 b .zero)))))

def shape (e : M) := at1 (appendPR shapeStep) e

theorem shape_rec (e : M) (nz : e ≠ Z) :
    let t := fieldM e 0
    let a := shape (fieldM e 1)
    let b := shape (fieldM e 2)
    shape e =
      if t = lit 7 then (if e = eBotM then O else Z)
      else if t = lit 8 then O else if t = lit 9 then O
      else if t = lit 10 then a
      else if t = lit 11 then (if a = O ∧ b = O then O else Z)
      else if t = lit 12 then b else Z := by
  intro t a b
  rw [shape,appendPR_eq]
  let tb := at1 (tablePR shapeStep) e
  change at2 shapeStep e tb = _
  unfold at2 shapeStep
  have hp0 : push e (push tb Fin.elim0) 0 = e := rfl
  have hp1 : push e (push tb Fin.elim0) 1 = tb := rfl
  simp only [pMatchIte,pAndE,pEqE,pNode0E,incE,priorE,fieldE,Equations.proj,
    Equations.zero,hp0,hp1]
  rw [priorM_tableM shapeStep (fieldM_lt_any nz 1),priorM_tableM shapeStep (fieldM_lt_any nz 2)]
  rfl

theorem shape_zero : shape (Z : M) = Z := by
  rw [shape,appendPR_eq]
  unfold at2 shapeStep
  have h (y : M) : push Z (push y Fin.elim0) 0 = Z := rfl
  simp only [pMatchIte,Equations.proj,h,fieldM_Z,Equations.zero]
  simp [← lit_zero,lit_eq_iff]

def Form (e : M) := shape e = O

theorem form_7  : Form (eBotM : M) := by
  unfold Form at *
  rw [shape_rec (eBotM) (Equations.nz _)]
  simp [eBotM,fieldM_node0_0,fieldM_node1_1,fieldM_node2_1,fieldM_node2_2,lit_eq_iff]

theorem form_8 (a b : M) : Form (eEqM a b : M) := by
  unfold Form at *
  rw [shape_rec (eEqM a b) (Equations.nz _)]
  simp [eEqM,fieldM_node2_0,fieldM_node1_1,fieldM_node2_1,fieldM_node2_2,lit_eq_iff]

theorem form_9 (a b : M) : Form (eApM a b : M) := by
  unfold Form at *
  rw [shape_rec (eApM a b) (Equations.nz _)]
  simp [eApM,fieldM_node2_0,fieldM_node1_1,fieldM_node2_1,fieldM_node2_2,lit_eq_iff]

theorem form_10 (a : M) (h : Form a) : Form (eNegM a : M) := by
  unfold Form at *
  rw [shape_rec (eNegM a) (Equations.nz _)]
  simp [eNegM,fieldM_node1_0,fieldM_node1_1,fieldM_node2_1,fieldM_node2_2,lit_eq_iff,h]

theorem form_11 (a b : M) (h : Form a) (g : Form b) : Form (eConjM a b : M) := by
  unfold Form at *
  rw [shape_rec (eConjM a b) (Equations.nz _)]
  simp [eConjM,fieldM_node2_0,fieldM_node1_1,fieldM_node2_1,fieldM_node2_2,lit_eq_iff,h,g]

theorem form_12 (s a : M) (h : Form a) : Form (eAllM s a : M) := by
  unfold Form at *
  rw [shape_rec (eAllM s a) (Equations.nz _)]
  simp [eAllM,fieldM_node2_0,fieldM_node1_1,fieldM_node2_1,fieldM_node2_2,lit_eq_iff,h]

#print axioms shape_rec
#print axioms shape_zero
end Closing
end StockSponsor.PRA.Delayed

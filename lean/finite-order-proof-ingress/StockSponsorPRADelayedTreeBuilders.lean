import StockSponsorPRADelayedIdentityShape

/-!
**Search terms** · treeCheck constructors | signed formula membership | universal fresh rule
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

theorem inside (a D : M) : memM a (consN a D) = O := by rw [memM_cons,ite_eq_left rfl]

theorem param_ok (s n : M) : at2 termOkPR s (ePM s n) = O := by
  apply (termOkM_iff ..).mpr
  refine ⟨?_,closedEM_p ..⟩
  rw [wfEM_rec,ePM,fieldM_node2_0,fieldM_node2_1,fieldM_node2_2,ite_eq_left rfl,ePM,ite_eq_left rfl]

theorem bound_ok {s a D : M} (h : memM (sNegM (eAllM s a)) D = O) :
    at2 freshOkPR (pairN s (brRoofM D)) (pairN a D) = O := by
  apply (freshOkM_iff ..).mpr
  have le := brRoofM_mem h
  rw [sNegM,fieldM_node1_1,roofM_rec] at le
  simp [eAllM,fieldM_node2_0,fieldM_node2_2,lit_eq_iff] at le
  exact ⟨le,leR _⟩

theorem check_bot {D : M} (h : memM (sPosM eBotM) D = O) :
    treeCheckM (node0M 0) D = O := by
  rw [treeCheckM_rec]
  simp (config := {decide := true}) only [fieldM_node0_0,
    StockStackGo.lit_eq,ite_true,ite_false]
  exact h

theorem check_clash {a b D : M} (p : memM (sPosM (eApM a b)) D = O)
    (q : memM (sNegM (eApM a b)) D = O) :
    treeCheckM (node2M 1 a b) D = O := by
  rw [treeCheckM_rec]
  simp (config := {decide := true}) only [fieldM_node2_0,fieldM_node2_1,fieldM_node2_2,
    StockStackGo.lit_eq,ite_true,ite_false]
  rw [p,q,ite_eq_left ⟨rfl,rfl⟩]

theorem check_equal {d D : M} (ok : lineCheckM d D = O)
    (q : memM (sNegM (eEqM (F (lineEndsM d)) (G (lineEndsM d)))) D = O) :
    treeCheckM (node1M 2 d) D = O := by
  rw [treeCheckM_rec]
  simp (config := {decide := true}) only [fieldM_node1_0,fieldM_node1_1,
    StockStackGo.lit_eq,ite_true,ite_false]
  rw [ok,q,ite_eq_left ⟨rfl,rfl⟩]

theorem check_impossible {a d D : M} (ok : lineCheckM d D = O)
    (e : lineEndsM d = pairN (eSuccM a) eZeroM) :
    treeCheckM (node2M 3 a d) D = O := by
  rw [treeCheckM_rec]
  simp (config := {decide := true}) only [fieldM_node2_0,fieldM_node2_1,fieldM_node2_2,
    StockStackGo.lit_eq,ite_true,ite_false]
  rw [ok,e,ite_eq_left rfl,ite_eq_left ⟨rfl,rfl⟩]

theorem check_deny {a t D : M} (h : memM (sPosM (eNegM a)) D = O)
    (ok : treeCheckM t (consN (sNegM a) D) = O) :
    treeCheckM (node2M 4 a t) D = O := by
  rw [treeCheckM_rec]
  simp (config := {decide := true}) only [fieldM_node2_0,fieldM_node2_1,fieldM_node2_2,
    StockStackGo.lit_eq,ite_true,ite_false]
  rw [h,ite_eq_right oneNeZero,ok]

theorem check_affirm {a t D : M} (h : memM (sNegM (eNegM a)) D = O)
    (ok : treeCheckM t (consN (sPosM a) D) = O) :
    treeCheckM (node2M 5 a t) D = O := by
  rw [treeCheckM_rec]
  simp (config := {decide := true}) only [fieldM_node2_0,fieldM_node2_1,fieldM_node2_2,
    StockStackGo.lit_eq,ite_true,ite_false]
  rw [h,ite_eq_right oneNeZero,ok]

theorem check_split {a b t D : M} (h : memM (sPosM (eConjM a b)) D = O)
    (ok : treeCheckM t (consN (sPosM a) (consN (sPosM b) D)) = O) :
    treeCheckM (node3M 6 a b t) D = O := by
  rw [treeCheckM_rec]
  simp (config := {decide := true}) only [fieldM_node3_0,fieldM_node3_1,fieldM_node3_2,fieldM_node3_3,
    StockStackGo.lit_eq,ite_true,ite_false]
  rw [h,ite_eq_right oneNeZero,ok]

theorem check_offer {a b t r D : M} (h : memM (sNegM (eConjM a b)) D = O)
    (l : treeCheckM t (consN (sNegM a) D) = O)
    (ok : treeCheckM r (consN (sNegM b) D) = O) :
    treeCheckM (node4M 7 a b t r) D = O := by
  rw [treeCheckM_rec]
  simp (config := {decide := true}) only [fieldM_node4_0,fieldM_node4_1,fieldM_node4_2,fieldM_node4_3,fieldM_node4_4,
    StockStackGo.lit_eq,ite_true,ite_false]
  rw [h,ite_eq_right oneNeZero,ite_eq_left l,ok]

theorem check_inst {s a v t D : M} (h : memM (sPosM (eAllM s a)) D = O)
    (tm : at2 termOkPR s v = O) (ok : treeCheckM t (consN (sPosM (plugM v Z a)) D) = O) :
    treeCheckM (node4M 8 s a v t) D = O := by
  rw [treeCheckM_rec]
  simp (config := {decide := true}) only [fieldM_node4_0,fieldM_node4_1,fieldM_node4_2,fieldM_node4_3,fieldM_node4_4,
    StockStackGo.lit_eq,ite_true,ite_false]
  simp only [h,tm,and_self,ite_true,oneNeZero,ite_false,ok]

theorem check_fresh {s a n t D : M} (h : memM (sNegM (eAllM s a)) D = O)
    (fr : at2 freshOkPR (pairN s n) (pairN a D) = O)
    (ok : treeCheckM t (consN (sNegM (plugM (ePM s n) Z a)) D) = O) :
    treeCheckM (node4M 9 s a n t) D = O := by
  rw [treeCheckM_rec]
  simp (config := {decide := true}) only [fieldM_node4_0,fieldM_node4_1,fieldM_node4_2,fieldM_node4_3,fieldM_node4_4,
    StockStackGo.lit_eq,ite_true,ite_false]
  simp only [h,fr,and_self,ite_true,oneNeZero,ite_false,ok]

#print axioms check_fresh
#print axioms check_inst
#print axioms check_offer
#print axioms bound_ok
end Closing
end StockSponsor.PRA.Delayed

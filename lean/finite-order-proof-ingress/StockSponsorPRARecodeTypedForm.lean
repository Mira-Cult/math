import StockSponsorPRARecodeFormulaRec

/-!
**Search terms** · wfPR implies native wfM | sorted atoms | quantifier-free binder recursion
-/
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8000
set_option maxHeartbeats 1800000

namespace StockSponsor.PRA.Recode
open Aperture.Bridge (PR)
open Aperture.Code (one two inc pair constant eqIf)
open Aperture.PRA
open Aperture.PRA.Finite
open Aperture.PRA.Finite.Printer (nodeN)
open StockModelSourceGrammar (Parsed)
open StockIndexedUnifiedPRArithmetic (field)
variable {M : Type} [Ops M] [Model M]

open StockIndexedSourcePRWell (wfPR depthTest)
open StockModelOrderedCat (size)
open Delayed.Roster (bumped bump_size)
open Delayed.Covariance (coord tagged width need gate join way tmcoord bin_coord neg_coord bind_coord
  bin_tag bind_tag depth_next double_ne input_depth coord_rec)
attribute [local instance] Classical.propDecidable
open Checker
open StockStackGo (lit_eq)

theorem atomTerms {f c s l r a b : M} (ha : Parsed .term a) (hb : Parsed .term b)
    (eq : ∀ m, coord f m = way s l r a b m) (h : at2 wfPR f c = O) :
    (s <ₚ F (env c) ∧ hasM (env c) l (tm a) ≠ Z) ∧ hasM (env c) r (tm b) ≠ Z := by
  obtain ⟨t,w,d⟩ := (checks _ _).mp h
  rw [tagged,eq,way,condZ] at t
  split at t
  case isFalse => exact False.elim (t rfl)
  split at t
  case isFalse => exact False.elim (t rfl)
  rename_i hl hr
  have top (u : M) : tmcoord u O = S (Delayed.Numeric.level u) := by
    rw [Delayed.Covariance.tm_eq,ite_eq_right oneNeZero,ite_eq_left rfl]
  rw [width,eq,way,condNZ oneNeZero,ite_eq_left rfl,top,top,hl,hr,maxM_le_iff,maxM_le_iff] at w
  have bd (i : M) (hi : i <ₚ size c) := d i hi
  have bl := bd l w.2.1
  have br := bd r w.2.2
  rw [need,eq,way,condS,ite_eq_right (double_ne _),maxM_le_iff,input_depth _ _ hl] at bl
  rw [need,eq,way,condS,ite_eq_right (double_ne _),maxM_le_iff,input_depth _ _ hr] at br
  rw [envWidth]
  exact ⟨⟨w.1,fitsTerm ha c l hl w.2.1 bl.1⟩,fitsTerm hb c r hr w.2.2 br.2⟩

theorem fmBin {j : Nat} (e : j = 4 ∨ j = 5 ∨ j = 6) (a b : M) :
    fm (node2M j a b) = pairN (lit j) (pairN (fm a) (fm b)) := by
  rcases e with rfl|rfl|rfl
  · exact fm_imp _ _
  · exact fm_and _ _
  · exact fm_or _ _

theorem fmBinder {j : Nat} (e : j = 7 ∨ j = 8) (s a : M) :
    fm (node2M j s a) = pairN (lit j) (pairN s (fm a)) := by
  rcases e with rfl|rfl
  · exact fm_all _ _
  · exact fm_ex _ _

theorem typedForm : ∀ a c : M, Parsed .formula a →
    at2 wfPR a c = O → wfM (env c) (fm a) ≠ Z := by
  refine formulaRec _ bumped ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · unfold wfM Printer.readN env fm G F pairN tri size; pra_matrix
  · unfold bumped F G fieldM pairN tri; pra_matrix
  · intro c _
    rw [fm_bot,wfBottom]; exact oneNeZero
  · intro s a b c ha hb h
    rw [fm_eq]
    apply (wfEq ..).mpr
    refine atomTerms ha hb ?_ h
    intro m
    rw [coord_rec (node3M 1 s a b) m (Equations.nz _)]
    simp (config := {decide:=true}) only [fieldM_node3_0,fieldM_node3_1,fieldM_node3_2,
      fieldM_node3_3,lit_eq,ite_true,ite_false]
  · intro s a b c ha hb h
    rw [fm_mem]
    apply (wfMem ..).mpr
    refine atomTerms ha hb ?_ h
    intro m
    rw [coord_rec (node3M 2 s a b) m (Equations.nz _)]
    simp (config := {decide:=true}) only [fieldM_node3_0,fieldM_node3_1,fieldM_node3_2,
      fieldM_node3_3,lit_eq,ite_true,ite_false]
  · intro a c _ ih h
    rw [fm_neg,wfNeg]
    exact ih (negCheck h)
  · intro j a b c e _ _ l r h
    obtain ⟨hl,hr⟩ := binCheck e h
    rw [fmBin e,wfBinary (Exec.ltLit (by omega)) (Exec.ltLit (by omega))]
    exact ⟨l hl,r hr⟩
  · intro j s a c e _ ih h
    obtain ⟨hs,ha⟩ := bindCheck e h
    rw [fmBinder e,wfQuant (Delayed.Template.lit_le (by omega)),envWidth,pushed _ _ hs]
    exact ⟨hs,ih ha⟩

#print axioms atomTerms
#print axioms typedForm
end StockSponsor.PRA.Recode

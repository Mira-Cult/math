import StockSponsorPRADelayedInstTerm
/-!
**Search terms** · induction | comprehension | raw formula substitution | lift through a binder | parser preservation
-/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1200000
namespace StockSponsor.PRA.Delayed.Inst
open Aperture.PRA
open Aperture.Bridge (PR)
open Numeric
open IndIngress
open StockSponsorSourceWordCheck (clauses)
open StockModelSourceGrammar (Parsed syntax_node syntax_case syntax_nonzero pickModel Slots SlotType)
open StockModelOrderedCat (size size_cons size_zero)
open StockIndexedSourcePRNumTransform (numPR shiftTmPR substNPR substNVar shiftNPR)
open StockIndexedSourcePRLift (numLiftPR numLiftVar tmLiftPR fullLiftPR)
open StockIndexedSourcePRSubst (fullSubPR)
open StockD4NominalSourceLegal (nominalScope)
open StockStackGo (lit_eq)
variable {M : Type} [Ops M] [Model M]
attribute [local instance] Classical.propDecidable

theorem grammar (a p s w : M) (ok : Parsed .formula a) (hw : Parsed .term w) (level_w : Numeric.level w = s) :
    Parsed .formula (liftAt s a (amount s p)) ∧ Parsed .formula (subAt s w a (amount s p)) := by
  refine form_induct (fun x r => Parsed .formula (liftAt s x (amount s r)) ∧
    Parsed .formula (subAt s w x (amount s r))) ?_ ?_ a p ok
  · unfold Parsed liftAt subAt key amount foldrM F G pairN tri
    pra_matrix
  intro x r parse l m
  have nz : x ≠ Z := fun e => syntax_nonzero .formula (by decide) (e ▸ parse)
  rw [lift_step]
  cases form_case x parse <;>
    simp (config := {decide := true}) only [fieldM_node0_0,fieldM_node1_0,fieldM_node2_0,
      fieldM_node3_0,lit_eq,ite_true,ite_false]
  case bot =>
    rw [case0 _ _ _ level_w]
    exact ⟨parsed_form (.bot),parsed_form (.bot)⟩
  case eq t x y px py =>
    rw [fieldM_node3_1,fieldM_node3_2,fieldM_node3_3,
      case1 _ _ _ _ _ _ level_w]
    exact ⟨parsed_form (.eq _ _ _ (lift px _ _) (lift py _ _)),parsed_form (.eq _ _ _ (replace px (shift hw _) _ _) (replace py (shift hw _) _ _))⟩
  case mem t x y px py =>
    rw [fieldM_node3_1,fieldM_node3_2,fieldM_node3_3,
      case2 _ _ _ _ _ _ level_w]
    exact ⟨parsed_form (.mem _ _ _ (lift px _ _) (lift py _ _)),parsed_form (.mem _ _ _ (replace px (shift hw _) _ _) (replace py (shift hw _) _ _))⟩
  case neg x px =>
    rw [fieldM_node1_1] at l
    rw [liftFetch_old _ _ _ 1 nz,fieldM_node1_1,
      case3 _ _ _ _ level_w]
    exact ⟨parsed_form (.neg _ (l px).1),parsed_form (.neg _ (l px).2)⟩
  case imp x y px py =>
    rw [fieldM_node2_1] at l
    rw [fieldM_node2_2,same_path _ (by decide)] at m
    rw [liftFetch_old _ _ _ 1 nz,liftFetch_old _ _ _ 2 nz,fieldM_node2_1,fieldM_node2_2,
      case4 _ _ _ _ _ level_w]
    exact ⟨parsed_form (.imp _ _ (l px).1 (m py).1),parsed_form (.imp _ _ (l px).2 (m py).2)⟩
  case conj x y px py =>
    rw [fieldM_node2_1] at l
    rw [fieldM_node2_2,same_path _ (by decide)] at m
    rw [liftFetch_old _ _ _ 1 nz,liftFetch_old _ _ _ 2 nz,fieldM_node2_1,fieldM_node2_2,
      case5 _ _ _ _ _ level_w]
    exact ⟨parsed_form (.conj _ _ (l px).1 (m py).1),parsed_form (.conj _ _ (l px).2 (m py).2)⟩
  case disj x y px py =>
    rw [fieldM_node2_1] at l
    rw [fieldM_node2_2,same_path _ (by decide)] at m
    rw [liftFetch_old _ _ _ 1 nz,liftFetch_old _ _ _ 2 nz,fieldM_node2_1,fieldM_node2_2,
      case6 _ _ _ _ _ level_w]
    exact ⟨parsed_form (.disj _ _ (l px).1 (m py).1),parsed_form (.disj _ _ (l px).2 (m py).2)⟩
  case all t x px =>
    rw [fieldM_node2_2,more_path _ (by decide)] at m
    rw [fieldM_node2_1,fieldM_node2_2,liftFetch_under _ _ _ _ _ (by decide),
      case7 _ _ _ _ _ level_w px]
    exact ⟨parsed_form (.all _ _ (m px).1),parsed_form (.all _ _ (m px).2)⟩
  case ex t x px =>
    rw [fieldM_node2_2,more_path _ (by decide)] at m
    rw [fieldM_node2_1,fieldM_node2_2,liftFetch_under _ _ _ _ _ (by decide),
      case8 _ _ _ _ _ level_w px]
    exact ⟨parsed_form (.ex _ _ (m px).1),parsed_form (.ex _ _ (m px).2)⟩

#print axioms grammar
end StockSponsor.PRA.Delayed.Inst

import StockSponsorPRADelayedInstGrammar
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

theorem num (op : PR 2) (c : M) (vars : ∀ i, Parsed .numeral (at2 op i c)) :
    ∀ w : M, Parsed .numeral w → Parsed .numeral (at2 (numPR op) w c) := by
  apply strongQF
  · unfold Parsed; pra_matrix
  intro w ih ok
  have nz : w ≠ Z := fun e => syntax_nonzero .numeral (by decide) (e ▸ ok)
  have l := ih _ (fieldM_lt_any nz 1)
  have r := ih _ (fieldM_lt_any nz 2)
  rw [walk_step _ _ _ nz]
  obtain ⟨j,u,xs,mem,size,rfl,chs⟩ := syntax_case .numeral (by decide) w ok
  simp only [clauses,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at mem
  rcases mem with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  all_goals
    simp (config := {decide := true}) only [fieldM_cons_zero,lit_eq,ite_true,ite_false]
  · exact vars _
  · exact ok
  all_goals
    rcases xs with _ | ⟨x,_ | ⟨y,_ | ⟨z,w⟩⟩⟩ <;> simp at size
  all_goals simp only [StockModelSourceGrammar.Slots,SlotType,
    StockModelSourceGrammar.vec,StockWordFields.nth,StockWordFields.tailN,headCons,tailCons] at chs
  · apply parsedIndNumSucc
    apply l
    change Parsed .numeral (fieldM (node1M 2 x) 1)
    rw [fieldM_node1_1]; exact chs.1
  all_goals
    apply bin _ _ _ (l ?_) (r ?_) (by decide)
    all_goals simp only [StockModelSourceGrammar.vec,fieldM_cons_succ,fieldM_cons_zero]
    · exact chs.1
    exact chs.2.1

theorem digit {a : M} (p : Parsed .term a) (tag : fieldM a 0 = lit 0) : Parsed .numeral (fieldM a 1) := by
  obtain ⟨j,u,xs,mem,size,rfl,chs⟩ := syntax_case .term (by decide) a p
  simp only [clauses,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at mem
  rcases mem with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · rcases xs with _ | ⟨x,_ | ⟨y,w⟩⟩ <;> simp at size
    change Parsed .numeral (fieldM (node1M 0 x) 1)
    rw [fieldM_node1_1]
    simpa only [StockModelSourceGrammar.Slots,SlotType,StockModelSourceGrammar.vec,
      StockWordFields.nth,StockWordFields.tailN,headCons] using chs.1
  rw [fieldM_cons_zero] at tag
  exact False.elim (lit_ne (by decide) tag)

#print axioms num
#print axioms digit
end StockSponsor.PRA.Delayed.Inst

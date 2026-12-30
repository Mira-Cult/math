import StockSponsorPRARecodeConstructors

/-!
**Search terms** · quantifier-free syntax induction | translated numeral canonicality | parameter under binders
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

open StockSponsorSourceWordCheck (clauses)
open StockModelSourceGrammar (syntax_case syntax_nonzero)
open Delayed (strongQF binaryQF)

inductive NumCase : M → Prop where
  | var (i : M) : NumCase (node1M 0 i)
  | zero : NumCase (node0M 1)
  | succ (a : M) : Parsed .numeral a → NumCase (node1M 2 a)
  | add (a b : M) : Parsed .numeral a → Parsed .numeral b → NumCase (node2M 3 a b)
  | mul (a b : M) : Parsed .numeral a → Parsed .numeral b → NumCase (node2M 4 a b)

theorem numCase {w : M} (ok : Parsed .numeral w) : NumCase w := by
  obtain ⟨j,u,xs,mem,size,rfl,chs⟩ := syntax_case .numeral (by decide) w ok
  simp only [clauses,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at mem
  rcases mem with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  all_goals
    rcases xs with _ | ⟨x,_ | ⟨y,_ | ⟨z,w⟩⟩⟩ <;> simp at size
  all_goals simp only [StockModelSourceGrammar.Slots,StockModelSourceGrammar.SlotType,
    StockModelSourceGrammar.vec,StockWordFields.nth,StockWordFields.tailN,headCons,tailCons] at chs
  · exact .var _
  · exact .zero
  · exact .succ _ chs.1
  · exact .add _ _ chs.1 chs.2.1
  · exact .mul _ _ chs.1 chs.2.1

inductive TermCase : M → Prop where
  | nat (a : M) : Parsed .numeral a → TermCase (node1M 0 a)
  | set (s i : M) : TermCase (node2M 1 s i)

theorem termCase {w : M} (ok : Parsed .term w) : TermCase w := by
  obtain ⟨j,u,xs,mem,size,rfl,chs⟩ := syntax_case .term (by decide) w ok
  simp only [clauses,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at mem
  rcases mem with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  all_goals
    rcases xs with _ | ⟨x,_ | ⟨y,_ | ⟨z,w⟩⟩⟩ <;> simp at size
  · simp only [StockModelSourceGrammar.Slots,StockModelSourceGrammar.SlotType,
      StockModelSourceGrammar.vec,StockWordFields.nth,StockWordFields.tailN,headCons] at chs
    exact .nat _ chs.1
  · exact .set _ _

theorem numInd (p : M → Prop) (q : QF p)
    (var : ∀ i, p (node1M 0 i)) (zero : p (node0M 1))
    (succ : ∀ a, Parsed .numeral a → p a → p (node1M 2 a))
    (add : ∀ a b, Parsed .numeral a → Parsed .numeral b → p a → p b → p (node2M 3 a b))
    (mul : ∀ a b, Parsed .numeral a → Parsed .numeral b → p a → p b → p (node2M 4 a b)) :
    ∀ w, Parsed .numeral w → p w := by
  apply strongQF
  · exact QF.imp (by unfold Parsed; pra_matrix) q
  intro w ih ok
  have nz : w ≠ Z := fun e => syntax_nonzero .numeral (by decide) (e ▸ ok)
  have l := ih _ (fieldM_lt_any nz 1)
  have r := ih _ (fieldM_lt_any nz 2)
  cases numCase ok with
  | var i => exact var i
  | zero => exact zero
  | succ a ha =>
    rw [fieldM_node1_1] at l
    exact succ a ha (l ha)
  | add a b ha hb =>
    rw [fieldM_node2_1] at l
    rw [fieldM_node2_2] at r
    exact add a b ha hb (l ha) (r hb)
  | mul a b ha hb =>
    rw [fieldM_node2_1] at l
    rw [fieldM_node2_2] at r
    exact mul a b ha hb (l ha) (r hb)

/-- The second recursive call may carry a new environment (only for a binder). -/
theorem formInd (p : M → M → Prop) (next : M → M → M)
    (q : QF (fun u => p (F u) (G u))) (qt : Term (fun u => next (F u) (G u)))
    (step : ∀ a e, Parsed .formula a →
      (Parsed .formula (fieldM a 1) → p (fieldM a 1) e) →
      (Parsed .formula (fieldM a 2) → p (fieldM a 2) (next a e)) → p a e)
    (a e : M) (ok : Parsed .formula a) : p a e := by
  let good := fun u : M => Parsed .formula (F u) → p (F u) (G u)
  let l := fun u : M => pairN (fieldM (F u) 1) (G u)
  let r := fun u : M => pairN (fieldM (F u) 2) (next (F u) (G u))
  have all : ∀ u, good u := by
    refine binaryQF good F l r ?_ ?_ ?_ ?_ ?_
    · exact QF.imp (by unfold Parsed F; pra_matrix) q
    · unfold F; pra_matrix
    · unfold l F G fieldM pairN tri; pra_matrix
    · unfold r pairN tri fieldM F
      unfold F at qt
      pra_matrix <;> exact qt
    intro u hl hr parse
    have nz : F u ≠ Z := fun h => syntax_nonzero .formula (by decide) (h ▸ parse)
    unfold l good at hl
    unfold r good at hr
    rw [fstPair,sndPair] at hl hr
    exact step _ _ parse (hl (fieldM_lt_any nz _)) (hr (fieldM_lt_any nz _))
  have root := all (pairN a e)
  unfold good at root
  rw [fstPair,sndPair] at root
  exact root ok

#print axioms numInd
#print axioms formInd
#print axioms termCase
end StockSponsor.PRA.Recode

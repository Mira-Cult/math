import StockModelStaticQuota
import StockModelCompilerChild
import StockModelOriginalCutSelect
import StockModelCutSecondCall

/-! All eight actual source leaves terminate their static Plan compiler
in exactly one turn. A provider computation is not a subproof request;
termination of the static stack does not assert shape of its returned Plan. -/
set_option autoImplicit false
set_option warningAsError true
namespace Aperture.PRA.StockModelCompilerZero
open Bridge Code
open StockSponsor.Static (Branch tick period)
open StockSponsor.Static.Rules
open StockModelOriginalCutSelect (cutTable actual_table)
open StockModelOriginalCompiler (network quota)
open StockModelCompilerChild (fetched prog seed)
open StockModelStaticDispatch (label chosen_entry chosen_return)
open StockModelStaticPlanTick (launch returned idle)
open StockModelCutTurnShape (pureSend)
open StockModelCutSecondCall (pure_return)
variable {M : Type} [Ops M] [Model M]

theorem turn_shape :
    caseId.box.turn = pureSend ∧ caseBotL.box.turn = pureSend ∧ caseProvider.box.turn = pureSend := by
  exact ⟨rfl,rfl,rfl⟩

def terminalTag (j : Nat) : Prop := j = 0 ∨ j = 1 ∨ 23 ≤ j ∧ j ≤ 28

theorem actual_row (j : Nat) (h : terminalTag j) :
    ∃ b : Branch, cutTable[j]? = some b ∧ b.turn = pureSend := by
  unfold terminalTag at h
  rcases h with a|a|⟨lo,hi⟩
  · subst j; exact ⟨caseId.box,rfl,turn_shape.1⟩
  · subst j; exact ⟨caseBotL.box,rfl,turn_shape.2.1⟩
  · have cases' : j = 23 ∨ j = 24 ∨ j = 25 ∨ j = 26 ∨ j = 27 ∨ j = 28 := by omega
    rcases cases' with h|h|h|h|h|h <;> subst j <;> exact ⟨caseProvider.box,rfl,turn_shape.2.2⟩

theorem opcode (p c t : M) :
    at1 StockSponsor.Static.Rules.opcode (pairN p (pairN c t)) = StockWordFields.nth p 0 := by
  let w := pairN p (pairN c t)
  let v := push w Fin.elim0
  have v0 : v 0 = w := rfl
  change eval (StockIndexedUnifiedPRArithmetic.field (one first (.proj 0)) 0) v = _
  rw [StockWordFields.field_model,oneE,Equations.proj,v0,fE]
  unfold w
  rw [fstPair]

theorem room (x : M) : O ≤ₚ quota x := by
  unfold quota
  rw [StockModelStaticQuota.period_succ]
  exact leSucc (leZ _)

theorem exact (x : M) (j : Nat) (h : terminalTag j)
    (tag : at1 StockSponsor.Static.Rules.opcode x = lit j) :
    ∃ b : Branch, cutTable[j]? = some b ∧ fetched x = pairN Z (at1 b.entry x) := by
  obtain ⟨b,hb,turn⟩ := actual_row j h
  have st0 : at1 network.entry x = label j (at1 b.entry x) := by
    change at1 StockSponsor.Static.Rules.table.entry x = _
    rw [actual_table]
    exact chosen_entry cutTable j StockSponsor.Static.Rules.opcode b x tag hb
  have localTurn : at1 b.turn (pairN (at1 b.entry x) (Z : M)) = pairN Z (at1 b.entry x) := by
    rw [turn]
    exact pure_return _ _
  have st1 : at1 network.turn (pairN (at1 network.entry x) Z) = pairN Z (at1 b.entry x) := by
    rw [st0]
    change at1 StockSponsor.Static.Rules.table.turn (pairN (label j (at1 b.entry x)) Z) = _
    rw [actual_table]
    exact chosen_return cutTable j StockSponsor.Static.Rules.opcode b _ _ _ hb localTurn
  have trace : run prog O (seed x) = pairN Z (at1 b.entry x) := by
    unfold O prog seed
    rw [runS,runZ]
    exact returned _ _ _ _ _ _ st1
  exact ⟨b,hb,Aperture.PRA.pad trace (idle _ _ _) (room x)⟩

theorem done (p c t : M) (j : Nat) (h : terminalTag j) (tag : StockWordFields.nth p 0 = lit j) :
    F (fetched (pairN p (pairN c t))) = Z := by
  obtain ⟨b,_,e⟩ := exact (pairN p (pairN c t)) j h ((opcode p c t).trans tag)
  rw [e,fstPair]

#print axioms turn_shape
#print axioms done
end Aperture.PRA.StockModelCompilerZero

import StockSponsorPRADelayedBoot
import StockD4BotRoof

/-!
**Search terms** · identity | falsity | ordered ports | signed terminal assembly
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

theorem identityRow (p c b : M) (tag : tagWord p = lit 0)
    (valid : at1 inferAt.out.pr (pairN p (pairN c b)) ≠ Z) :
    let w := pairN p (pairN c b)
    wanted baseOk w (at1 StockD4IdRoof.asm w) := by
  intro w
  have ht : at1 StockSponsor.Static.Rules.opcode w = lit 0 := by
    rw [StockModelCompilerZero.opcode]
    exact tag
  obtain ⟨lj,lk,hp,hn⟩ := StockD4IdRoof.ports p c b tag valid
  unfold wanted
  rw [StockD4IdRoof.emitted p c b,plan_mk,StockD4OriginalTerminal.id_plan w ht]
  refine ⟨base_intro (planReserveM_nz _) ?_,rfl⟩
  rw [chosen,instr_mk,fieldM_node3_0]
  simp [table,StockD4CodeMux.branches,StockD4CodeMux.select,lit_eq_iff]
  apply (StockD4CodeBasicGeneral.link_eval _ _).mpr
  rw [instr_mk,fieldM_node3_1,fieldM_node3_2,fieldM_node3_3,frame_mk,plan_mk]
  exact ⟨⟨lj,hp⟩,⟨lk,hn⟩,rfl⟩

theorem bottomRow (p c b : M) (tag : tagWord p = lit 1) :
    let w := pairN p (pairN c b)
    wanted baseOk w (at1 StockD4BotRoof.asm w) := by
  intro w
  have ht : at1 StockSponsor.Static.Rules.opcode w = lit 1 := by
    rw [StockModelCompilerZero.opcode]
    exact tag
  obtain ⟨lj,hp⟩ := StockD4BotRoof.port p c b tag
  unfold wanted
  rw [StockD4BotRoof.emitted p c b,plan_mk,StockD4OriginalTerminal.bot_plan w ht]
  refine ⟨base_intro (planReserveM_nz _) ?_,rfl⟩
  rw [chosen,instr_mk,fieldM_node1_0]
  simp [table,StockD4CodeMux.branches,StockD4CodeMux.select,lit_eq_iff]
  apply (StockD4CodeBasicGeneral.bot_eval _ _).mpr
  rw [instr_mk,fieldM_node1_1,frame_mk,plan_mk]
  exact ⟨⟨lj,hp⟩,rfl⟩

#print axioms identityRow
#print axioms bottomRow
end StockSponsor.PRA.Delayed

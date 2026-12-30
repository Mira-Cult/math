import StockSponsorPRADelayedInst
import StockSponsorPRADelayedLogical
import StockSponsorPRADelayedWitnessReady

/-!
**Search terms** · allL exR exact bill | guard quotation | packed witness instruction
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

open StockD4CodeHeader (mkPR packed)
open StockIndexedUnifiedPRScaffold (valuePR)
open Aperture.Code (constant)
open StockSponsor.Static (Rep)



namespace Witness
open StockModelCutRootRoutes (guards)
open Static.Rules (At Return mkAllL)
open Aperture.Tier.RigidLazyCompiler.SourceCodes (proof)
open StockIndexedUnifiedPRArithmetic (inspectNode)
open Static (source_node)

set_option maxRecDepth 8000
set_option maxHeartbeats 3000000

abbrev setting := (At.scenePR (shape:=mkAllL)).param Return
abbrev sortArg := (At.operand (shape:=mkAllL) 1 (fun z => z.1)
  (by intro z; unfold mkAllL; rw [proof,source_node,inspectNode]; rfl)).param Return
abbrev formulaArg := (At.operand (shape:=mkAllL) 2 (fun z => z.2.1)
  (by intro z; unfold mkAllL; rw [proof,source_node,inspectNode]; rfl)).param Return
abbrev termArg := (At.operand (shape:=mkAllL) 3 (fun z => z.2.2.1)
  (by intro z; unfold mkAllL; rw [proof,source_node,inspectNode]; rfl)).param Return

def termPR := (setting.second.first.Scope_term termArg).out.pr
abbrev exSetting := (At.scenePR (shape:=Static.Rules.mkExR)).param Return
abbrev exSort := (At.operand (shape:=Static.Rules.mkExR) 1 (fun z => z.1)
  (by intro z; unfold Static.Rules.mkExR; rw [proof,source_node,inspectNode]; rfl)).param Return
abbrev exFormula := (At.operand (shape:=Static.Rules.mkExR) 2 (fun z => z.2.1)
  (by intro z; unfold Static.Rules.mkExR; rw [proof,source_node,inspectNode]; rfl)).param Return
abbrev exTerm := (At.operand (shape:=Static.Rules.mkExR) 3 (fun z => z.2.2.1)
  (by intro z; unfold Static.Rules.mkExR; rw [proof,source_node,inspectNode]; rfl)).param Return


def cost : Bool → PR 1
  | false => (Rep.Bool_false.Port_witness setting.second.first setting.first setting.second.second
      sortArg formulaArg termArg).Plan_reserve.out.pr
  | true => (Rep.Bool_true.Port_witness exSetting.second.first exSetting.first exSetting.second.second
      exSort exFormula exTerm).Plan_reserve.out.pr

def allShell (guard : PR 4) :=
  Shell.inst guards termPR (.deny (constant 0)
    (.offer (constant 0) (.custom (cost false) guard)
      (.affirm (constant 0) (tipOne ⟨4,⟨1,some 0⟩,⟨0,none⟩⟩))))

def exShell (guard : PR 4) :=
  Shell.affirm atR (Shell.inst (constant 0) termPR (.deny (constant 0)
    (.offer (constant 0) (.custom (cost true) guard)
      (tipOne ⟨4,⟨0,none⟩,⟨1,some 0⟩⟩))))


theorem term_value (p c b L v : M) :
    at1 termPR (packet (pairN p (pairN c b)) L v) = Numeric.term (StockWordFields.nth p 3) b := by
  rw [termPR,Numeric.term_eval,setting,termArg,packet,param_rep,Rep_first_M,Rep_second_M,param_rep]
  unfold At.operand At.scenePR Static.Rules.scene
  erw [Rep_via_M,Calc_input_M,Rep_pair_M,Rep_pair_M,sndPair,fstPair,StockD4OldRootSigned.s_eval,
      Rep_extract_M,Rep_via_M,Calc_input_M,Rep_first_M,Static.Occurrence.inputWord,
      Rep_ofInput_M,fstPair,Template.field_nth]

#print axioms term_value
end Witness
end StockSponsor.PRA.Delayed

import StockSponsorPRADelayedWitnessQuote

/-!
**Search terms** · object PRA descent | non-variable numerical witnesses | five provider rules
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

namespace Key
open Static (Rep)
open RichGentzen (E Tree Br)
open Closing (proof shut Form fixed guard_shape)
open Numeric (held)
open Aperture.Code (left right constant)
open StockD4CodeHeader (mkPR packed)
open PortPeel (peel)
set_option maxHeartbeats 600000

open Static (Task Calc Clause Branch binary)
open Numeric (runNum no_calls)
open StockLogicalInput23 (GuardKey)
open StockModelEmptyGuardRoster (binary_m)
open Z3Source (Tm NumTm)
variable {X : Type} {u : X → Nat}

open StockD4OldRootSigned (rootG c_eval)
open StockWordFields (nth)
open Witness (frameAt tagOf)
open Roster (Visible roster guard_hit)
open Numeric (guard term readName)
open Static.Occurrence (inputWord)
open StockIndexedUnifiedPRTableAt (three)
open Aperture.Code (add pred)

variable {ctx : X → Z3Source.Ctx} {tm : X → Tm} {m : X → Nat} {a : X → E} {C : X → Br}

variable {l : X → Static.Scope}
open StockModelSourceGrammar (Parsed)
open StockIndexedSourcePRTermCheck (termHasPR)
open Aperture.Code (chooseZero)

variable {s : X → Z3Source.SortTy} {a' : X → Z3Source.Fm} {q : X → Z3Source.Seq} {j : X → Bool}
set_option maxRecDepth 8000
set_option maxHeartbeats 3000000

open Witness (cost setting exSetting termArg formulaArg sortArg exTerm exSort exFormula)
open Static.Rules (At)
open StockD4OldRootSigned (s_eval)

theorem guards (ex : Bool) (code : PR 2) (num : NumericCase (M:=M) ex code) :
    Witness.GuardSound (M:=M) ex (program ex code) := by
  intro p c b L v h w D
  unfold w D
  cases ex <;> rw [cost] <;> apply witness_ok _ code num p c b h
  all_goals first
    | (rw [Rep.Bool_false,Calc_K_M]; rfl)
    | (rw [Rep.Bool_true,Calc_K_M]; rfl)
    | (rw [Static.Occurrence.target,Rep_change_M]; apply Eigen.sameRoof)
    | skip
  all_goals
    try simp only [packet,Rep_first_M,Rep_second_M,setting,exSetting,termArg,formulaArg,
      sortArg,exTerm,exSort,exFormula,param_rep]
    try unfold At.operand At.scenePR Static.Rules.scene
    first
    | (erw [Rep_extract_M,Rep_via_M,Calc_input_M,Rep_first_M,Static.Occurrence.inputWord,
        Rep_ofInput_M,fstPair,Template.field_nth])
    | (erw [Rep_via_M,Calc_input_M,Rep_pair_M,Rep_pair_M]; simp only [sndPair,fstPair,s_eval,c_eval])
    | skip

open Aperture.PRA.Object (Derives plain)
theorem afterVariables (g h : PR 2)
    (num : ∀ (N : Type) [Ops N] [Model N], NumericCase (M:=N) false g ∧ NumericCase (M:=N) true h)
    (theory : ∀ (N : Type) [Ops N] [Model N], Nominal.Remaining N) :
    Derives plain [] StockSponsor.PRA.Object.targetMatrix ∧
    Derives plain [] StockSponsor.PRA.Object.orderEmbedMatrix :=
  Nominal.afterEigen (program false g) (program true h)
    (fun N _ _ => ⟨guards _ _ (num N).1,guards _ _ (num N).2⟩) theory

#print axioms guards
#print axioms afterVariables
end Key
end StockSponsor.PRA.Delayed

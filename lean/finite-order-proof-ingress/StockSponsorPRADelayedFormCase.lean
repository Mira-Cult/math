import StockSponsorPRADelayedBinaryQF
import StockSponsorPRADelayedStrong
import StockD4QuantNominalAtoms
import StockSponsorPRADelayedSubKey

/-!
**Search terms** · formula parser inversion | all nine formula constructors | recursive slots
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

namespace Numeric
open Static (Rep)
open Static.NumFold (step)
open StockIndexedUnifiedPRTableAt (appendAt tableAt)
open StockIndexedSourcePRScope (srcTag srcField testTag)
open StockLegacyInitGate (equalEval)
open StockWordFields (const_model)
open StockModelEmptyGuardRoster (binary_m)


open RichGentzen (E)
open Static (Pack)
open StockIndexedUnifiedPRRawPaintRows (mapVec)
open StockIndexedUnifiedPRScaffold (lookupPR)
open StockRawAppend (app app_cons app_zero)
open Aperture.Code (eqIf left right constant)

variable {X : Type} {u : X → Nat} {l : X → Static.Scope} {s : X → Z3Source.SortTy}

open Static (Task Calc Clause Branch)
open Template (numWord tmWord shift)
open Z3Source (NumTm Tm)

open Static.EqProgram (equation Data zero higher)
open Static (code)
open StockD4BotRender (menu)
open StockD4OldRootSigned (FmPR)



open StockD4NominalSourceLegal (nominalScope)


open StockIndexedSourcePRNumTransform (numPR numStep src1 src2 buildNode shiftNPR substNPR substNVar shiftTmPR)


open StockIndexedSourcePRSubst (termSubPR termStep)
open StockIndexedSourcePRScope (levelPR)
open StockIndexedSourcePRTermCheck (termHasPR)
open StockModelSourceGrammar (Parsed)

open StockIndexedSourcePRSubst (fullSubPR fstep src3)

open StockSponsorSourceWordCheck (clauses)

inductive FormCase : M → Prop where
  | bot : FormCase (node0M 0)
  | eq (s a b : M) : Parsed .term a → Parsed .term b → FormCase (node3M 1 s a b)
  | mem (s a b : M) : Parsed .term a → Parsed .term b → FormCase (node3M 2 s a b)
  | neg (a : M) : Parsed .formula a → FormCase (node1M 3 a)
  | imp (a b : M) : Parsed .formula a → Parsed .formula b → FormCase (node2M 4 a b)
  | conj (a b : M) : Parsed .formula a → Parsed .formula b → FormCase (node2M 5 a b)
  | disj (a b : M) : Parsed .formula a → Parsed .formula b → FormCase (node2M 6 a b)
  | all (s a : M) : Parsed .formula a → FormCase (node2M 7 s a)
  | ex (s a : M) : Parsed .formula a → FormCase (node2M 8 s a)

theorem form_case (w : M) (p : Parsed .formula w) : FormCase w := by
  obtain ⟨j,l,xs,mem,size,rfl,chs⟩ := StockModelSourceGrammar.syntax_case .formula (by decide) w p
  simp only [clauses,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at mem
  rcases mem with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  all_goals
    rcases xs with _ | ⟨x,_ | ⟨y,_ | ⟨z,_ | ⟨u,r⟩⟩⟩⟩ <;> simp at size
  all_goals simp only [StockModelSourceGrammar.Slots,StockModelSourceGrammar.SlotType,
    StockModelSourceGrammar.vec,StockWordFields.nth,StockWordFields.tailN,headCons,tailCons] at chs
  · exact .bot
  · exact .eq _ _ _ chs.2.1 chs.2.2.1
  · exact .mem _ _ _ chs.2.1 chs.2.2.1
  · exact .neg _ chs.1
  · exact .imp _ _ chs.1 chs.2.1
  · exact .conj _ _ chs.1 chs.2.1
  · exact .disj _ _ chs.1 chs.2.1
  · exact .all _ _ chs.2.1
  · exact .ex _ _ chs.2.1

#print axioms form_case
end Numeric
end StockSponsor.PRA.Delayed

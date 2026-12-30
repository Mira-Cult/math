import StockSponsorPRADelayedGrammar
import StockSponsorPRADelayedStrong
import StockD4QuantNominalAtoms
import StockSponsorPRADelayedStable

/-!
**Search terms** · witness termOkPR | parsed original terms | guard substitution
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


open StockModelSourceGrammar (Parsed syntax_case)
open StockSponsorSourceWordCheck (clauses)

abbrev numFrame := (Rep.ofInput (fun x : NumTm × Static.Scope => (Tm.num x.1,x.2))).second

theorem term_num_eval (w b : M) (t : fieldM w 0 = lit 0) :
    term w b = number (oldPR numFrame) (fieldM w 1) (pairN w b) := by
  rw [term_value]
  apply no_calls
  unfold tmTable
  refine dispatch_hit_all_M (i:=0) ((fm_tag w b).trans t) rfl ?_
  refine pure_all_M ?_
  dsimp only [Task.box,Clause.box,Rep.finish,Rep.into,Calc.pure,id_eq,tmRules,Static.Scope.terms,
    Static.TmRec.numCase]
  rw [num_at,Rep_extract_M,Rep_first_M,Rep_ofInput_M,fstPair]

theorem term_set_eval (w b : M) (t : fieldM w 0 = lit 1) :
    term w b = readName b (S (fieldM w 1)) (fieldM w 2) := by
  rw [term_value]
  apply no_calls
  unfold tmTable
  refine dispatch_hit_all_M (i:=1) ((fm_tag w b).trans t) rfl ?_
  refine pure_all_M ?_
  dsimp only [Task.box,Clause.box,Rep.finish,Rep.into,Calc.pure,id_eq,tmRules,Static.Scope.terms,
    Static.TmRec.setVarCase]
  rw [read_eval]
  unfold Rep.sortSet
  simp only [Calc_succ_M,Rep_extract_M,Rep_first_M,Rep_second_M,Rep_ofInput_M,fstPair,sndPair]

theorem term_tag (w : M) (ok : Parsed .term w) :
    fieldM w 0 = lit 0 ∨ fieldM w 0 = lit 1 := by
  obtain ⟨j,l,xs,mem,_,rfl,_⟩ := syntax_case .term (by decide) w ok
  rw [fieldM_cons_zero]
  simp only [clauses,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at mem
  rcases mem with ⟨rfl,_⟩|⟨rfl,_⟩
  · exact .inl rfl
  · exact .inr rfl

theorem stable_term (w b : M) (ok : Parsed .term w) (h : at1 nominalScope b = O) :
    Stable (term w b) := by
  rcases term_tag _ ok with tag|tag
  · rw [term_num_eval _ _ tag]
    apply stable_num
    rw [numFrame,Rep_second_M,Rep_ofInput_M,sndPair]
    exact h
  · rw [term_set_eval _ _ tag]
    exact stable_name _ _ _ h

theorem witness_guard (s w b : M) (ok : Parsed .term w) (h : at1 nominalScope b = O) :
    at2 termOkPR s (term w b) = O ∧
    plugM (term w b) Z (guard s (slot 0)) = guard s (term w b) := by
  have v := stable_term w b ok h
  exact ⟨(termOkM_iff ..).mpr v.1,open_guard _ _ v.2⟩

#print axioms term_num_eval
#print axioms term_set_eval
#print axioms stable_term
#print axioms witness_guard
end Numeric
end StockSponsor.PRA.Delayed

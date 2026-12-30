import StockSponsorPRADelayedJobResult

/-!
**Search terms** · Cap.wrap | concrete continuation | proof frames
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

namespace Linked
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

open StockIndexedUnifiedPRScaffold (lookupPR dropPR)
open StockModelOrderedCat (size len_map)
open StockIndexedUnifiedPRRawPaintRows (mapVec)
open StockScopedLinkedNumber (Basis Layout)
open RichGentzen (Names Line)
open Numeric (readName)

open Static (closeBound tick period)
open Static.Numerals (Term clauses)
variable {t : X → Term} {w : X → E}
set_option maxRecDepth 8000
set_option maxHeartbeats 2000000

open Aperture.Code (eqIf)
open StockIndexedUnifiedPRTable (priorPR appendPR tablePR)
open StockLegacyInitGate (equalEval)

open Static.Numerals (Gauge)
open NumberRank (runc plus mul carry)

open Static.Numerals
open NumberLocal (box_cast Rep_answer_M historical)

open NumberLocal (kind_eval starts runs steps)
open Closing (input_fst answer_val not_empty)
open StockRawAppend (app)
open Static (Piece)

open NumberLocal (opcode)

open Static.Wrapping
open Static (Cap)
def wrap (q t : M) := at1 wrapPR.out.pr (pairN q t)
def applyCaps (xs t : M) := foldrM (Static.binary wrapPR.out.pr) xs t

theorem apply_nil (t : M) : applyCaps Z t = t := foldrM_Z ..
theorem apply_cons (h xs t : M) :
    applyCaps (consN h xs) t = wrap h (applyCaps xs t) := by
  rw [applyCaps,foldrM_cons,binary_m]; rfl

theorem complete_pair (xs D t : M) : complete (pairN xs D) t = applyCaps xs t := by
  rw [complete,fstPair]; rfl

theorem cap_tag (a b : M) :
    at1 (Aperture.Code.hd (left (.proj 0))) (pairN a b) = fieldM a 0 :=
  Closing.readTag_left_M ..

theorem wrap_notT (a t : M) :
    wrap (node1M 0 a) t = node2M 4 a t := by
  unfold wrap wrapPR
  rw [caseTag_hit (i:=0) (f:=notTCase.out.pr) (by rw [cap_tag,fieldM_node1_0]) rfl]
  unfold notTCase
  rw [Closing.Tree_notT_val,Rep_extract_M,Rep_first_M,Rep_second_M,Rep_ofInput_M,
    fstPair,sndPair,fieldM_node1_1]

theorem wrap_notF (a t : M) :
    wrap (node1M 1 a) t = node2M 5 a t := by
  unfold wrap wrapPR
  rw [caseTag_hit (i:=1) (f:=notFCase.out.pr) (by rw [cap_tag,fieldM_node1_0]) rfl]
  unfold notFCase
  rw [Closing.Tree_notF_val,Rep_extract_M,Rep_first_M,Rep_second_M,Rep_ofInput_M,
    fstPair,sndPair,fieldM_node1_1]

theorem wrap_andT (a b t : M) :
    wrap (node2M 2 a b) t = node3M 6 a b t := by
  unfold wrap wrapPR
  rw [caseTag_hit (i:=2) (f:=andTCase.out.pr) (by rw [cap_tag,fieldM_node2_0]) rfl]
  unfold andTCase
  rw [Closing.Tree_andT_val,Rep_extract_M,Rep_extract_M,Rep_first_M,Rep_second_M,Rep_ofInput_M,
    fstPair,sndPair,fieldM_node2_1,fieldM_node2_2]

theorem wrap_andF (a b c t : M) :
    wrap (node3M 3 a b c) t = node4M 7 a b c t := by
  unfold wrap wrapPR
  rw [caseTag_hit (i:=3) (f:=andFCase.out.pr) (by rw [cap_tag,fieldM_node3_0]) rfl]
  unfold andFCase
  rw [Closing.Tree_andF_val,Rep_extract_M,Rep_extract_M,Rep_extract_M,Rep_first_M,Rep_second_M,Rep_ofInput_M,
    fstPair,sndPair,fieldM_node3_1,fieldM_node3_2,fieldM_node3_3]

theorem wrap_allT (a b c t : M) :
    wrap (node3M 4 a b c) t = node4M 8 a b c t := by
  unfold wrap wrapPR
  rw [caseTag_hit (i:=4) (f:=allTCase.out.pr) (by rw [cap_tag,fieldM_node3_0]) rfl]
  unfold allTCase
  rw [Closing.Tree_allT_val,Rep_extract_M,Rep_extract_M,Rep_extract_M,Rep_first_M,Rep_second_M,Rep_ofInput_M,
    fstPair,sndPair,fieldM_node3_1,fieldM_node3_2,fieldM_node3_3]

theorem wrap_fresh (a b c t : M) :
    wrap (node3M 5 a b c) t = node4M 9 a b c t := by
  unfold wrap wrapPR
  rw [caseTag_hit (i:=5) (f:=freshCase.out.pr) (by rw [cap_tag,fieldM_node3_0]) rfl]
  unfold freshCase
  rw [Closing.Tree_fresh_val,Rep_extract_M,Rep_extract_M,Rep_extract_M,Rep_first_M,Rep_second_M,Rep_ofInput_M,
    fstPair,sndPair,fieldM_node3_1,fieldM_node3_2,fieldM_node3_3]

theorem wrap_betaT (a b c t : M) :
    wrap (node3M 6 a b c) t = node4M 10 a b c t := by
  unfold wrap wrapPR
  rw [caseTag_hit (i:=6) (f:=betaTCase.out.pr) (by rw [cap_tag,fieldM_node3_0]) rfl]
  unfold betaTCase
  rw [Closing.Tree_betaT_val,Rep_extract_M,Rep_extract_M,Rep_extract_M,Rep_first_M,Rep_second_M,Rep_ofInput_M,
    fstPair,sndPair,fieldM_node3_1,fieldM_node3_2,fieldM_node3_3]

theorem wrap_betaF (a b c t : M) :
    wrap (node3M 7 a b c) t = node4M 11 a b c t := by
  unfold wrap wrapPR
  rw [caseTag_hit (i:=7) (f:=betaFCase.out.pr) (by rw [cap_tag,fieldM_node3_0]) rfl]
  unfold betaFCase
  rw [Closing.Tree_betaF_val,Rep_extract_M,Rep_extract_M,Rep_extract_M,Rep_first_M,Rep_second_M,Rep_ofInput_M,
    fstPair,sndPair,fieldM_node3_1,fieldM_node3_2,fieldM_node3_3]

#print axioms wrap_allT
#print axioms wrap_andF
#print axioms wrap_betaT
end Linked
end StockSponsor.PRA.Delayed

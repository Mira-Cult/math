import StockSponsorPRADelayedEigenReady

/-!
**Search terms** · scope roof congruence | scene projection | frame invariance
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

namespace Eigen
open StockD4EigenSource
open Static (Rep)
open StockWordFields (nth)
open Numeric (guard slot bindScope held)
open Roster (bumped)
set_option maxRecDepth 8000
set_option maxHeartbeats 3000000

open StockD4GuardWidth (map_congr keys_congr)
theorem sameRoof {X Y : Type} {u : X → Nat} {v : Y → Nat}
    {l : X → Static.Scope} {r : Y → Static.Scope}
    {c : X → Z3Source.Ctx} {d : Y → Z3Source.Ctx}
    {a : X → Z3Source.Seq} {b : Y → Z3Source.Seq}
    (L : Rep u l) (R : Rep v r) (C : Rep u c) (D : Rep v d)
    (A : Rep u a) (B : Rep v b) (x y : M)
    (scope : at1 L.out.pr x = at1 R.out.pr y)
    (ctx : at1 C.out.pr x = at1 D.out.pr y)
    (seq : at1 A.out.pr x = at1 B.out.pr y) :
    at1 (L.Scope_roof C A).out.pr x = at1 (R.Scope_roof D B).out.pr y := by
  unfold Rep.Scope_roof
  dsimp only
  erw [Rep_append_M,Rep_append_M,Rep_append_M,Rep_append_M]
  unfold Rep.Scope_header
  dsimp only
  erw [Rep_change_M,Rep_change_M,tabulate_eval,tabulate_eval,tabulate_eval,tabulate_eval,
    tabulate_eval,tabulate_eval,Rep.Seq_ant,Rep.Seq_ant,Rep.Seq_suc,Rep.Seq_suc,
    Rep_extract_M,Rep_extract_M,Rep_extract_M,Rep_extract_M,seq,keys_congr C D x y ctx]
  have join {a b c d : M} (e : a = b) (f : c = d) : StockRawAppend.app a c =
      StockRawAppend.app b d := by rw [e,f]
  refine join (join ?_ ?_) ?_
  · apply StockD4GuardWidth.map_congr
    intro i
    simp only [binary_M,Rep_Signed_pos_M,Numeric.guard_rep,Numeric.read_eval,param_rep,
      Rep_first_M,Rep_second_M,item_rep,scope]
  · apply StockD4GuardWidth.map_congr
    intro i
    erw [binary_M,binary_M,Rep_Signed_pos_M,Rep_Signed_pos_M,Rep.Scope_expression,
      Rep.Scope_expression,Static.FmRec.applyAt,Static.FmRec.applyAt,Rep_ofCode_M,
      Rep_ofCode_M,Rep_pair_M,Rep_pair_M,param_rep,param_rep,item_rep,item_rep,scope]
  · apply StockD4GuardWidth.map_congr
    intro i
    erw [binary_M,binary_M,Rep_Signed_neg_M,Rep_Signed_neg_M,Rep.Scope_expression,
      Rep.Scope_expression,Static.FmRec.applyAt,Static.FmRec.applyAt,Rep_ofCode_M,
      Rep_ofCode_M,Rep_pair_M,Rep_pair_M,param_rep,param_rep,item_rep,item_rep,scope]

open Static.Occurrence (inputWord)
open StockModelCutFirstCall (sceneRaw)
open StockModelEmptyGuardRoster (one_m first_m second_m src_m)

theorem sameScene (w : M) : at1 allRoof.out.pr w = at1 target.out.pr w := by
  rw [Static.Occurrence.target,Rep_change_M]
  apply sameRoof
  · change at1 (one Aperture.Code.first (one Aperture.Code.second (one sceneRaw (.proj 0)))) w = _
    rw [one_m,one_m,one_m,src_m,first_m,second_m]
    unfold sceneRaw at1
    rw [pairE,sndPair,pairE,fstPair]; rfl
  · change at1 (one Aperture.Code.first (one sceneRaw (.proj 0))) w = _
    rw [one_m,one_m,src_m,first_m]
    unfold sceneRaw at1
    rw [pairE,fstPair]; rfl
  · change at1 (one Aperture.Code.second (one Aperture.Code.second (one sceneRaw (.proj 0)))) w = _
    rw [one_m,one_m,one_m,src_m,second_m,second_m]
    unfold sceneRaw at1
    rw [pairE,sndPair,pairE,sndPair]

#print axioms sameRoof
#print axioms sameScene
end Eigen
end StockSponsor.PRA.Delayed

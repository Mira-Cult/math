import StockSponsorPRADelayedIdentityAtoms

/-!
**Search terms** · identity clauses | double sign | nested binder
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

namespace Closing
open Static (Rep Branch dispatch readTag)
open Static.Identity (Data eqCase apCase negCase andCase allCase trivialCase)
open Aperture.Code (left right)
set_option maxHeartbeats 700000
open RichGentzen (E Tree Br Line)
open Static (Task Clause)
variable {X : Type} {u : X → Nat}

set_option linter.unusedSimpArgs false
open Static.Identity (atom)

theorem input_fst (u v : X → Nat) (x : M) :
    at1 (Static.input (fun a => Aperture.Batch.encode (u a) (v a))).fst.pr x = F x := by
  rw [Calc_fst_M,Calc_input_M]

theorem answer_val {A : Type} [Static.Pack A] (u : X → Nat) (g : X → A) (x : M) :
    at1 (Rep.answer u g).out.pr x = G x := by
  unfold Rep.answer; rw [Calc_snd_M, Calc_input_M]

theorem not_empty {a : M} {j : Nat} (tag : fieldM a 0 = lit j) (nz : j ≠ 0) : a ≠ Z := by
  intro e
  rw [e,fieldM_Z,← lit_zero] at tag
  exact lit_ne (Ne.symm nz) tag

theorem read_10 (a L D : M) (tag : fieldM a 0 = lit 10) :
    let b := fieldM a 1
    let x := shut L Z b
    proof a L D = node2M 4 x (node2M 5 x
      (proof b L (consN (sPosM x) (consN (sNegM x) D)))) := by
  intro b x
  apply finish
  unfold reader
  refine dispatch_hit_all_M (i:=10) ((readTag_left_M ..).trans tag) rfl ?_
  refine clause_bind_all_M (Mid:=fun y => y = proof b L (consN (sPosM x) (consN (sNegM x) D))) ?_ ?_
  · refine invoke_all_M ?_ (fun y hy => hy.trans ?_)
    · erw [Rep_pair_M,Rep_extract_M,Rep_first_M,Rep_ofInput_M,fstPair,fstPair]
      exact fieldM_lt_any (not_empty tag (by decide)) _
    erw [Rep_pair_M,Rep_pair_M,Rep_cons_M (A:=RichGentzen.Signed),Rep_Signed_pos_M,
      Rep_cons_M (A:=RichGentzen.Signed),Rep_Signed_neg_M]
    simp only [Rep_cons_M,Rep_Signed_pos_M,Rep_Signed_neg_M,closing_val,Rep_K_M,lit_zero,
      Rep_extract_M,Rep_first_M,Rep_second_M,Rep_ofInput_M,fstPair,sndPair]
    rfl
  intro y hy
  refine pure_all_M ?_
  erw [Tree_notT_val,Tree_notF_val,Rep_via_M,input_fst,answer_val,
    fstPair,sndPair,hy,closing_val,Rep_K_M,lit_zero,Rep_extract_M,
    Rep_first_M,Rep_first_M,Rep_second_M,Rep_ofInput_M,fstPair,sndPair,fstPair]

#print axioms read_10
end Closing
end StockSponsor.PRA.Delayed

import StockSponsorPRADelayedQuote

/-!
**Search terms** · witness quote | source guard frame | allL exR | actual compiler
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

theorem witness_ok (ex : Bool) (code : PR 2) (num : NumericCase (M:=M) ex code)
    (p c b : M) (h : Source (tagOf ex) p c b)
    (choice : Rep u j) (f : Rep u l) (r : Rep u ctx) (hdr : Rep u q)
    (sort : Rep u s) (body : Rep u a') (t : Rep u tm) (x : M)
    (ch : at1 choice.out.pr x = lit ex.toNat)
    (fr : at1 f.out.pr x = b) (cr : at1 r.out.pr x = c) (tr : at1 t.out.pr x = nth p 3)
    (sr : at1 sort.out.pr x = nth p 1) (ar : at1 body.out.pr x = nth p 2)
    (roof : at1 (f.Scope_roof r hdr).out.pr x = at1 target.out.pr (pairN p (pairN c b))) :
    let y := at2 (program ex code) (pairN p (pairN c b)) (frameAt ex p c b)
    at2 baseOk y (frameAt ex p c b) = O ∧
      plan y = at1 (choice.Port_witness f r hdr sort body t).Plan_reserve.out.pr x := by
  intro y
  have ready := Witness.ready ex p c b h
  have lev : at1 sort.level.out.pr x = nth p 1 := sr
  have g : at1 ((f.Scope_term t).E_plug (Rep.K 0) (sort.E_guard (Rep.K 0).E_slot)).out.pr x =
      guard (nth p 1) (term (nth p 3) b) := by
    rw [Rep_E_plug_M,Numeric.term_eval,Rep_K_M,Numeric.guard_rep,Rep.E_slot,args1_M,Rep_K_M,
      lit_zero,tr,fr,sr]
    exact ready.test
  have v : at1 ((f.Scope_bind sort).Scope_expression body).out.pr x =
      render (nth p 2) (Numeric.bindScope (nth p 1) b) := by
    rw [Rep.Scope_expression,Static.FmRec.applyAt,Rep_ofCode_M,Rep_pair_M,Numeric.bind_eval,sr,fr,ar]
    rfl
  have bodyEq : at1 ((f.Scope_term t).E_plug (Rep.K 0)
      ((f.Scope_bind sort).Scope_expression body)).out.pr x =
      render (Witness.body (nth p 1) (nth p 2) (nth p 3)) b := by
    rw [Rep_E_plug_M,Numeric.term_eval,Rep_K_M,lit_zero,tr,fr,v]
    exact ready.opened
  erw [Rep_Plan_reserve_M,Rep.Port_witness,bit,ch]
  cases ex
  · rw [ite_eq_left (show lit false.toNat = (Z : M) from rfl)]
    apply quote_ok false code num p c b h _ _ _ _ _ _ _ fr cr tr
    · rw [Rep_K_M]; rfl
    · exact g
    · simp only [Rep_cons_M,Rep_Signed_pos_M,Rep_Signed_neg_M,Rep_E_conj_M,Rep_E_neg_M,g,bodyEq,roof]
      rfl
  · rw [ite_eq_right (show lit true.toNat ≠ (Z : M) from Equations.nz _)]
    apply quote_ok true code num p c b h _ _ _ _ _ _ _ fr cr tr
    · rw [Rep_K_M]; rfl
    · exact g
    · simp only [Rep_cons_M,Rep_Signed_pos_M,Rep_Signed_neg_M,Rep_E_conj_M,Rep_E_neg_M,g,bodyEq,roof]
      rw [Rep_E_all_M,lev,Rep_E_neg_M,Rep_E_conj_M,Numeric.guard_rep,Rep.E_slot,args1_M,
        Rep_K_M,lit_zero,sr,v]
      rfl

#print axioms witness_ok
end Key
end StockSponsor.PRA.Delayed

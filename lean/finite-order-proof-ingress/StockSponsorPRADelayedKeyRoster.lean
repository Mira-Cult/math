import StockSponsorPRADelayedBinaryQF
import StockSponsorPRADelayedStrong
import StockD4QuantNominalAtoms
import StockSponsorPRADelayedKeyBlock

/-!
**Search terms** · guard key enumeration | scope_keys | flat map membership | context depth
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

namespace Roster
open Static (Rep)

open StockIndexedUnifiedPRRawPaintRows (mapVec)
open StockModelOrderedCat (size len_map)
open StockRawAppend (app app_cons app_zero)
open Numeric (mergeList merge_eval)
open Static (binary)
variable {X : Type} {u : X → Nat} {c : X → Z3Source.Ctx}

theorem mem_flat (f : PR 2) (w b t i : M)
    (eq : ∀ j, at2 f j w = block j (valAtM j b)) (xs : M) :
    memM (pairN t i) (foldrM mergeList (at2 (mapVec f) xs w) Z) = O ↔
      memM t xs = O ∧ i <ₚ valAtM t b := by
  let l := fun r => memM (pairN t i) (foldrM mergeList (at2 (mapVec f) r w) Z) = O
  let u := fun r => memM t r = O ∧ i <ₚ valAtM t b
  have all : ∀ r, (l r → u r) ∧ (u r → l r) := by
    apply strongQF
    · unfold l u memM foldrM LTh LEq; pra_matrix
    intro r ih
    by_cases z : r = Z
    · unfold l u
      rw [z,mapVec_Z,foldrM_Z,memM_Z,memM_Z]
      exact ⟨fun h => False.elim (Equations.nz _ h.symm),fun h => h.1⟩
    obtain ⟨j,q,rfl⟩ : ∃ j q, r = consN j q := ⟨_,_,(cons_eta r z).symm⟩
    have e := ih _ (consGrows _ _)
    unfold l u
    rw [mapVec_cons,foldrM_cons,merge_eval,mem_append,eq,member_block,memM_cons]
    by_cases jt : j = t
    · subst j
      rw [ite_eq_left rfl]
      exact ⟨fun h => ⟨rfl,h.elim And.right (fun g => (e.1 g).2)⟩,fun h => .inl ⟨rfl,h.2⟩⟩
    rw [ite_eq_right jt]
    exact ⟨fun h => h.elim (fun a => False.elim (jt a.1.symm)) e.1,fun h => .inr (e.2 h)⟩
  exact ⟨(all xs).1,(all xs).2⟩

open StockIndexedUnifiedPRScaffold (lookupPR)

theorem depth_eval {s : X → Z3Source.SortTy} (z : Rep u c) (t : Rep u s) (w : M) :
    at1 (z.Ctx_depth t).out.pr w = valAtM (at1 t.out.pr w) (at1 z.out.pr w) := by
  rw [Rep.Ctx_depth,Rep.List_getD,Rep_change_M,valAtM_eq_lookup]
  have h : at1 (z.get? t.level).out.pr w = at2 lookupPR (at1 t.out.pr w) (at1 z.out.pr w) := by
    rw [Rep.get?,Calc_combine_M]; rfl
  have a := Rep_K_M (u:=u) 0 w
  unfold at1 at h a
  unfold at1 Rep.getD
  rw [chooseE,oneE,predE,h,a,lit_zero]
  by_cases e : at2 lookupPR (at1 t.out.pr w) (at1 z.out.pr w) = Z
  · erw [e,condZ,predZ]
  exact condNZ e _ _

theorem member_keys (z : Rep u c) (w t i : M) :
    memM (pairN t i) (at1 z.Scope_keys.out.pr w) = O ↔
      t <ₚ size (at1 z.out.pr w) ∧ i <ₚ valAtM t (at1 z.out.pr w) := by
  unfold Rep.Scope_keys Rep.flatMap Rep.flat
  rw [Rep_change_M,Rep_change_M,Rep_foldRight_M,tabulate_eval,Rep_nil_M,range_rep]
  have len : at1 z.length.out.pr w = size (at1 z.out.pr w) := by
    unfold Rep.length Static.fromCalc
    rw [Calc_change_M,Calc_len_M]; rfl
  rw [len,← in_range]
  apply mem_flat
  intro j
  rw [binary_M,tabulate_eval,range_rep,depth_eval,param_rep]
  have so : at1 (Rep.item (A:=Nat) u).SortTy_ofLevel.out.pr (pairN j w) = j := item_rep _ _ _
  rw [so,block]
  apply StockD4GuardWidth.map_congr
  intro k
  rw [binary_M,Rep_pair_M,param_rep,item_rep,so,key_pair]

#print axioms member_keys
end Roster
end StockSponsor.PRA.Delayed

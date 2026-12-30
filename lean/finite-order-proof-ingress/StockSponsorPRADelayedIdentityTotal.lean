import StockSponsorPRADelayedClosingMore

/-!
**Search terms** · identity provider | oldID | all-model recursion on formula codes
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

def reader : Branch :=
  let b := trivialCase.box
  dispatch (readTag (left (.proj 0)))
    [b,b,b,b,b,b,b,b,eqCase.box,apCase.box,negCase.box,andCase.box,allCase.box]
def rank := (Rep.ofInput (id : Data → Data)).first.out.pr

theorem value (w : M) : at1 Static.Identity.read.out.pr w =
    closeVal reader.entry reader.turn reader.bound rank w := by
  unfold Static.Identity.read Static.combine
  exact close_eval _ _ _

theorem height (x : M) : at1 rank x = Aperture.PRA.F x := by rw [rank,Rep_first_M,Rep_ofInput_M]

theorem readTag_left_M (a b : M) : at1 (readTag (left (.proj 0))) (pairN a b) = fieldM a 0 := by
  unfold at1 readTag
  have hp0 : push (pairN a b) Fin.elim0 0 = pairN a b := rfl
  rw [headE, leftE, Equations.proj, hp0, fstPair]
  by_cases hz : a = Z
  · rw [hz, StockPairRaw.head_zero, fieldM_Z]
  · conv => rhs; rw [← cons_eta a hz, fieldM_cons_zero]

private theorem Calc_input_fst_M {X : Type} (u v : X → Nat) (x : M) :
    at1 (StockSponsor.Static.input (fun a => Aperture.Batch.encode (u a) (v a))).fst.pr x = Aperture.PRA.F x := by
  rw [Calc_fst_M, Calc_input_M]

-- Specialize the recursion argument of fromTree_terminates to the formula projection.
theorem total (w : M) : Terminates reader.entry reader.turn reader.bound rank w := by
  let Pre : PR 2 := inc .zero
  let Post : PR 3 := inc .zero
  have hPre : ∀ x : M, at2 Pre Z x = O := fun _ => by unfold at2 Pre; rw [incE, Equations.zero]; rfl
  have hPost : ∀ x y : M, at3 Post Z x y = O := fun _ _ => by unfold at3 Post; rw [incE, Equations.zero]; rfl
  have hhh := height (M:=M)
  have hres := close_rec_local_M reader.entry reader.turn reader.bound rank Pre Post Z (fun x _ => by
    change BranchAllM reader x _ _ _
    unfold reader
    let tx := Aperture.PRA.F x
    have htag : at1 (readTag (left (.proj 0))) x = fieldM tx 0 :=
      (congrArg (at1 (readTag (left (.proj 0)))) (StockPairRaw.pair_eta x).symm).trans (readTag_left_M ..)
    by_cases c0 : fieldM tx 0 = lit 0
    · exact dispatch_hit_all_M (i := 0) (htag.trans c0) rfl (pure_all_M (hPost _ _))
    have hnz : tx ≠ Z := fun ez => c0 (by rw [ez, fieldM_Z, lit_zero])
    by_cases c1 : fieldM tx 0 = lit 1
    · exact dispatch_hit_all_M (i := 1) (htag.trans c1) rfl (pure_all_M (hPost _ _))
    by_cases c2 : fieldM tx 0 = lit 2
    · exact dispatch_hit_all_M (i := 2) (htag.trans c2) rfl (pure_all_M (hPost _ _))
    by_cases c3 : fieldM tx 0 = lit 3
    · exact dispatch_hit_all_M (i := 3) (htag.trans c3) rfl (pure_all_M (hPost _ _))
    by_cases c4 : fieldM tx 0 = lit 4
    · exact dispatch_hit_all_M (i := 4) (htag.trans c4) rfl (pure_all_M (hPost _ _))
    by_cases c5 : fieldM tx 0 = lit 5
    · exact dispatch_hit_all_M (i := 5) (htag.trans c5) rfl (pure_all_M (hPost _ _))
    by_cases c6 : fieldM tx 0 = lit 6
    · exact dispatch_hit_all_M (i := 6) (htag.trans c6) rfl (pure_all_M (hPost _ _))
    by_cases c7 : fieldM tx 0 = lit 7
    · exact dispatch_hit_all_M (i := 7) (htag.trans c7) rfl (pure_all_M (hPost _ _))
    by_cases c8 : fieldM tx 0 = lit 8
    · exact dispatch_hit_all_M (i := 8) (htag.trans c8) rfl (pure_all_M (hPost _ _))
    by_cases c9 : fieldM tx 0 = lit 9
    · exact dispatch_hit_all_M (i := 9) (htag.trans c9) rfl (pure_all_M (hPost _ _))
    by_cases c10 : fieldM tx 0 = lit 10
    · refine dispatch_hit_all_M (i := 10) (htag.trans c10) rfl ?_
      refine clause_bind_all_M (Mid := fun _ => True) ?_ (fun _ _ => pure_all_M (hPost _ _))
      refine invoke_all_M ⟨?_, hPre _⟩ (fun _ _ => trivial)
      erw [hhh, hhh, Rep_pair_M, Rep_extract_M, Rep_first_M, Rep_ofInput_M, fstPair]
      exact fieldM_lt_any hnz 1
    by_cases c11 : fieldM tx 0 = lit 11
    · refine dispatch_hit_all_M (i := 11) (htag.trans c11) rfl ?_
      refine clause_bind_all_M (Mid := fun _ => True) ?_ (fun y1 _ => ?_)
      · refine invoke_all_M ⟨?_, hPre _⟩ (fun _ _ => trivial)
        erw [hhh, hhh, Rep_pair_M, Rep_extract_M, Rep_first_M, Rep_ofInput_M, fstPair]
        exact fieldM_lt_any hnz 1
      · refine clause_bind_all_M (Mid := fun _ => True) ?_ (fun _ _ => pure_all_M (hPost _ _))
        refine clause_before_all_M ?_
        rw [Calc_input_fst_M, fstPair]
        refine invoke_all_M ⟨?_, hPre _⟩ (fun _ _ => trivial)
        erw [hhh, hhh, Rep_pair_M, Rep_extract_M, Rep_first_M, Rep_ofInput_M, fstPair]
        exact fieldM_lt_any hnz 2
    by_cases c12 : fieldM tx 0 = lit 12
    · refine dispatch_hit_all_M (i := 12) (htag.trans c12) rfl ?_
      refine clause_bind_all_M (Mid := fun _ => True) ?_ (fun _ _ => pure_all_M (hPost _ _))
      refine invoke_all_M ⟨?_, hPre _⟩ (fun _ _ => trivial)
      erw [hhh, hhh, Rep_pair_M, Rep_extract_M, Rep_first_M, Rep_ofInput_M, fstPair]
      exact fieldM_lt_any hnz 2
    have high : (lit 13 : M) ≤ₚ fieldM tx 0 := by
      rcases leOrLt (lit 13) (fieldM tx 0) with h|h
      · exact h
      obtain ⟨i,lo,e⟩ := below_lit _ _ h
      have r : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 := by omega
      rcases r with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> contradiction
    exact dispatch_oob_all_M (by rw [htag]; exact high) (hPost _ _)) w (hPre _)
  exact hres.1

#print axioms total
#print axioms value
end Closing
end StockSponsor.PRA.Delayed

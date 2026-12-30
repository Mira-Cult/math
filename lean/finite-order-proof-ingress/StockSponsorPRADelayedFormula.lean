import StockSponsorPRADelayedDispatch

/-!
**Search terms** · formula recursion | actual historical dispatcher | all-model termination | scoped expression rendering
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

open StockD4OldRootSigned (FmPR)
open StockD4BotRender (menu entryTag)
open StockSponsor.Static (Rep readTag combine)
open Aperture.Code (left)
open StockPairRaw (head_zero)

-- Adapt the LocalAll induction of StockSponsorPRAFromTree.fromTree_terminates
-- to the nine formula clauses. The rank ignores the varying scope.
def fmRank : PR 1 := (Rep.ofInput (id : Z3Source.Fm × Static.Scope → Z3Source.Fm × Static.Scope)).first.out.pr

theorem fm_rank (a : M) : at1 fmRank a = Aperture.PRA.F a := by
  unfold fmRank; rw [Rep_first_M,Rep_ofInput_M]

theorem fm_tag (a b : M) : at1 entryTag (pairN a b) = fieldM a 0 := by
  unfold at1 entryTag readTag
  have hp0 : push (pairN a b) Fin.elim0 0 = pairN a b := rfl
  rw [headE,leftE,Equations.proj,hp0,fstPair]
  by_cases hz : a = Z
  · rw [hz,head_zero,fieldM_Z]
  · conv => rhs; rw [← cons_eta a hz,fieldM_cons_zero]

theorem input_fst {X : Type} (u v : X → Nat) (x : M) :
    at1 (Static.input (fun a => Aperture.Batch.encode (u a) (v a))).fst.pr x = Aperture.PRA.F x := by
  rw [Calc_fst_M,Calc_input_M]

theorem fm_value (x : M) :
    at1 FmPR x = closeVal StockD4BotRender.table.entry StockD4BotRender.table.turn StockD4BotRender.table.bound fmRank x := by
  unfold FmPR Static.FmRec.run Static.combine
  exact close_eval _ _ x

theorem below_lit (x : M) (n : Nat) (h : x <ₚ lit n) : ∃ j : Nat, j < n ∧ x = lit j := by
  induction n with
  | zero => exact False.elim (lt_not_le h (leZ _))
  | succ n ih =>
    rw [lit_succ] at h
    by_cases he : x = lit n
    · exact ⟨n,Nat.lt_succ_self n,he⟩
    rcases leOrLt (lit n : M) x with a|a
    · exact False.elim (he (le_antisym_M (lePred h) a))
    obtain ⟨j,hj,e⟩ := ih a
    exact ⟨j,Nat.lt_succ_of_lt hj,e⟩

set_option maxHeartbeats 3000000 in
theorem fm_total (t b : M) :
    Terminates StockD4BotRender.table.entry StockD4BotRender.table.turn StockD4BotRender.table.bound fmRank (pairN t b) := by
  let Pre : PR 2 := inc .zero
  let Post : PR 3 := inc .zero
  have hp : ∀ x : M, at2 Pre Z x = O := fun _ => by unfold at2 Pre; rw [incE,Equations.zero]; rfl
  have hq : ∀ x y : M, at3 Post Z x y = O := fun _ _ => by unfold at3 Post; rw [incE,Equations.zero]; rfl
  have hres := close_rec_local_M StockD4BotRender.table.entry StockD4BotRender.table.turn StockD4BotRender.table.bound fmRank Pre Post Z (fun x _ => by
    change BranchAllM StockD4BotRender.table x _ _ _
    unfold StockD4BotRender.table menu
    let tx := Aperture.PRA.F x
    have tag : at1 entryTag x = fieldM tx 0 := (congrArg (at1 entryTag)
      (StockPairRaw.pair_eta x).symm).trans (fm_tag tx (G x))
    by_cases c0 : fieldM tx 0 = lit 0
    · exact dispatch_hit_all_M (i:=0) (tag.trans c0) rfl (pure_all_M (hq _ _))
    have hnz : tx ≠ Z := fun ez => c0 (by rw [ez,fieldM_Z,lit_zero])
    by_cases c1 : fieldM tx 0 = lit 1
    · exact dispatch_hit_all_M (i:=1) (tag.trans c1) rfl (pure_all_M (hq _ _))
    by_cases c2 : fieldM tx 0 = lit 2
    · exact dispatch_hit_all_M (i:=2) (tag.trans c2) rfl (pure_all_M (hq _ _))
    by_cases c3 : fieldM tx 0 = lit 3
    · refine dispatch_hit_all_M (i:=3) (tag.trans c3) rfl ?_
      refine clause_bind_all_M (Mid := fun _ => True) ?_ (fun _ _ => pure_all_M (hq _ _))
      refine invoke_all_M ⟨?_,hp _⟩ (fun _ _ => trivial)
      rw [fm_rank,fm_rank,Rep_pair_M,Rep_extract_M,Rep_first_M,Rep_ofInput_M,fstPair]
      exact fieldM_lt_any hnz 1
    by_cases c4 : fieldM tx 0 = lit 4
    · refine dispatch_hit_all_M (i:=4) (tag.trans c4) rfl ?_
      refine clause_bind_all_M (Mid := fun _ => True) ?_ (fun _ _ => ?_)
      · refine invoke_all_M ⟨?_,hp _⟩ (fun _ _ => trivial)
        rw [fm_rank,fm_rank,Rep_pair_M,Rep_extract_M,Rep_first_M,Rep_ofInput_M,fstPair]
        exact fieldM_lt_any hnz 1
      · refine clause_bind_all_M (Mid := fun _ => True) ?_ (fun _ _ => pure_all_M (hq _ _))
        refine clause_before_all_M ?_
        rw [input_fst,fstPair]
        refine invoke_all_M ⟨?_,hp _⟩ (fun _ _ => trivial)
        rw [fm_rank,fm_rank,Rep_pair_M,Rep_extract_M,Rep_first_M,Rep_ofInput_M,fstPair]
        exact fieldM_lt_any hnz 2
    by_cases c5 : fieldM tx 0 = lit 5
    · refine dispatch_hit_all_M (i:=5) (tag.trans c5) rfl ?_
      refine clause_bind_all_M (Mid := fun _ => True) ?_ (fun _ _ => ?_)
      · refine invoke_all_M ⟨?_,hp _⟩ (fun _ _ => trivial)
        rw [fm_rank,fm_rank,Rep_pair_M,Rep_extract_M,Rep_first_M,Rep_ofInput_M,fstPair]
        exact fieldM_lt_any hnz 1
      · refine clause_bind_all_M (Mid := fun _ => True) ?_ (fun _ _ => pure_all_M (hq _ _))
        refine clause_before_all_M ?_
        rw [input_fst,fstPair]
        refine invoke_all_M ⟨?_,hp _⟩ (fun _ _ => trivial)
        rw [fm_rank,fm_rank,Rep_pair_M,Rep_extract_M,Rep_first_M,Rep_ofInput_M,fstPair]
        exact fieldM_lt_any hnz 2
    by_cases c6 : fieldM tx 0 = lit 6
    · refine dispatch_hit_all_M (i:=6) (tag.trans c6) rfl ?_
      refine clause_bind_all_M (Mid := fun _ => True) ?_ (fun _ _ => ?_)
      · refine invoke_all_M ⟨?_,hp _⟩ (fun _ _ => trivial)
        rw [fm_rank,fm_rank,Rep_pair_M,Rep_extract_M,Rep_first_M,Rep_ofInput_M,fstPair]
        exact fieldM_lt_any hnz 1
      · refine clause_bind_all_M (Mid := fun _ => True) ?_ (fun _ _ => pure_all_M (hq _ _))
        refine clause_before_all_M ?_
        rw [input_fst,fstPair]
        refine invoke_all_M ⟨?_,hp _⟩ (fun _ _ => trivial)
        rw [fm_rank,fm_rank,Rep_pair_M,Rep_extract_M,Rep_first_M,Rep_ofInput_M,fstPair]
        exact fieldM_lt_any hnz 2
    by_cases c7 : fieldM tx 0 = lit 7
    · refine dispatch_hit_all_M (i:=7) (tag.trans c7) rfl ?_
      refine clause_bind_all_M (Mid := fun _ => True) ?_ (fun _ _ => pure_all_M (hq _ _))
      refine invoke_all_M ⟨?_,hp _⟩ (fun _ _ => trivial)
      rw [fm_rank,fm_rank,Rep_pair_M,Rep_extract_M,Rep_first_M,Rep_ofInput_M,fstPair]
      exact fieldM_lt_any hnz 2
    by_cases c8 : fieldM tx 0 = lit 8
    · refine dispatch_hit_all_M (i:=8) (tag.trans c8) rfl ?_
      refine clause_bind_all_M (Mid := fun _ => True) ?_ (fun _ _ => pure_all_M (hq _ _))
      refine invoke_all_M ⟨?_,hp _⟩ (fun _ _ => trivial)
      rw [fm_rank,fm_rank,Rep_pair_M,Rep_extract_M,Rep_first_M,Rep_ofInput_M,fstPair]
      exact fieldM_lt_any hnz 2
    rcases leOrLt (lit 9 : M) (fieldM tx 0) with high|low
    · exact dispatch_oob_all_M (by rw [tag]; exact high) (hq _ _)
    obtain ⟨j,hj,eq⟩ := below_lit _ _ low
    have cases' : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8 := by omega
    rcases cases' with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> contradiction) (pairN t b) (hp _)
  exact hres.1

theorem fm_finish (t b y : M) (loc : BranchAllM StockD4BotRender.table (pairN t b)
    (fun a => Aperture.PRA.F a <ₚ t) (fun a ans => ans = at1 FmPR a) (fun out => out = y)) :
    at1 FmPR (pairN t b) = y := by
  rw [fm_value]
  obtain ⟨out,rfl,hM⟩ := loc.toLocalM (at1 FmPR) (fun _ _ => rfl)
  refine (clause_unfold_M (Nat.le_refl _) (hM.weaken (fun a ans ⟨hlt,heq⟩ => ?_) (Nat.le_refl _))).2
  refine ⟨by rw [fm_rank,fm_rank,fstPair]; exact hlt,?_,(heq.trans (fm_value _)).symm⟩
  rw [← StockPairRaw.pair_eta a]
  exact fm_total _ _

#print axioms fm_total
#print axioms fm_finish
end StockSponsor.PRA.Delayed

import StockSponsorPRADelayedReadBase

/-!
**Search terms** · Matrix.build | EqSubst | two-scope formula traversal | FmRec termination

Adapt Delayed.fm_total to the Matrix rules. The recursive argument is the
authored subformula even when a binder pushes a new view and signed frame.
-/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1600000
set_option maxRecDepth 6000
namespace StockSponsor.PRA.Delayed.Covariance
open Aperture.Bridge (PR)
open Aperture.PRA
open Aperture.Code (inc)
open Static (Rep Branch)
open Static.Matrix (rules View)
open StockD4BotRender (entryTag)
open Z3Source (Fm SortTy Tm)
open RichGentzen (E Br Tree)
attribute [local instance] Classical.propDecidable
variable {M : Type} [Ops M] [Model M]
variable {X : Type} {u : X → Nat} {v : X → View} {f : X → Fm} {c : X → Br}

def menu : List Branch :=
  [(Static.FmRec.botCase rules).box,(Static.FmRec.eqCase rules).box,(Static.FmRec.memCase rules).box,
   (Static.FmRec.negCase rules).box,(Static.FmRec.impCase rules).box,(Static.FmRec.andCase rules).box,
   (Static.FmRec.orCase rules).box,(Static.FmRec.allCase rules).box,(Static.FmRec.exCase rules).box]
def table := Static.dispatch entryTag menu
def buildPR := (Static.FmRec.run rules).out.pr

theorem value (x : M) :
    at1 buildPR x = closeVal table.entry table.turn table.bound fmRank x := by
  unfold buildPR Static.FmRec.run Static.combine
  exact close_eval _ _ x

set_option maxHeartbeats 3000000 in
theorem total (t b : M) :
    Terminates table.entry table.turn table.bound fmRank (pairN t b) := by
  let Pre : PR 2 := inc .zero
  let Post : PR 3 := inc .zero
  have hp : ∀ x : M, at2 Pre Z x = O := fun _ => by unfold at2 Pre; rw [incE,Equations.zero]; rfl
  have hq : ∀ x y : M, at3 Post Z x y = O := fun _ _ => by unfold at3 Post; rw [incE,Equations.zero]; rfl
  have hres := close_rec_local_M table.entry table.turn table.bound fmRank Pre Post Z (fun x _ => by
    change BranchAllM table x _ _ _
    unfold table menu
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

theorem finish (t b y : M) (loc : BranchAllM table (pairN t b)
    (fun a => Aperture.PRA.F a <ₚ t) (fun a ans => ans = at1 buildPR a) (fun out => out = y)) :
    at1 buildPR (pairN t b) = y := by
  rw [value]
  obtain ⟨out,rfl,hM⟩ := loc.toLocalM (at1 buildPR) (fun _ _ => rfl)
  refine (clause_unfold_M (Nat.le_refl _) (hM.weaken (fun a ans ⟨hlt,heq⟩ => ?_) (Nat.le_refl _))).2
  refine ⟨by rw [fm_rank,fm_rank,fstPair]; exact hlt,?_,(heq.trans (value _)).symm⟩
  rw [← StockPairRaw.pair_eta a]
  exact total _ _

#print axioms total
#print axioms finish
end StockSponsor.PRA.Delayed.Covariance

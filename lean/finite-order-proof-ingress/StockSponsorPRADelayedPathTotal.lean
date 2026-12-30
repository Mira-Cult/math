import StockSponsorPRADelayedPathPadding
import StockSponsorPRADelayedDRecRead
/-!
**Search terms** · EqSubst | historical Relate | descriptor height | move and ask bounds
-/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1600000
namespace StockSponsor.PRA.Delayed.Paths
open Aperture.PRA
open StockD4NominalSourceLegal (nominalScope cons_iff)
open StockModelOrderedCat (size size_cons size_zero)
open StockPairRaw (cons_eta)
open Numeric
variable {M : Type} [Ops M] [Model M]

open Aperture.Bridge (PR)
open StockIndexedSourcePRScope (formPR formStep natPR termPR testTag compareCoord)
open StockIndexedSourcePRWell (wfPR depthTest depthTestStep)
open StockIndexedUnifiedPRTableAt (appendAt tableAt)
open StockLegacyInitGate (equalEval)
open StockWordFields (const_model)
open StockStackGo (lit_eq)
attribute [local instance] Classical.propDecidable


open StockIndexedUnifiedPRTable (priorPR)
open StockIndexedSourcePRScope (srcField)
open StockIndexedUnifiedPRRawRoles (big)
open Aperture.Code (inc)

open Aperture.Code (one two left right constant add chooseZero)
open StockIndexedUnifiedPRBadTest (times)
open Static (period tick)
open RelateCodeModel (rawAsk rawMove)
open ExtDiagonalLink (linkM descriptor)
open ReadDispatch (historical)

open Static (Calc Rep closeBound)
open Static.Relate (Job Link Need clauses D weight ht_le)
open RelateCodeModel (calc_mul calc_scale solve_eval)
variable {X : Type} {u : X → Nat} {l : X → Bool} {s : X → Z3Source.SortTy}
variable {v : X → Link} {a : X → Need} {d : X → D}

open DRecWire (menu rankAt tagAt caseList rankPR runAt)
open Static (Pack endRules exposureRules)
variable {J B : Type} [Pack J] [Pack B] {f : D → J → B}

def Total (M : Type) [Ops M] [Model M] (op : Static.DRec.Rules f) :=
  ∀ w : M, Terminates (menu op).entry (menu op).turn (menu op).bound (rankPR J) w
local macro "checkTraversal" op:ident contextType:ident modelType:ident : tactic =>
  `(tactic| (
  intro w
  let Pre : PR 2 := inc .zero
  let Post : PR 3 := inc .zero
  have hp : ∀ x : $modelType, at2 Pre Z x = O := fun _ => by unfold at2 Pre; rw [incE,Equations.zero]; rfl
  have hq : ∀ x y : $modelType, at3 Post Z x y = O := fun _ _ => by unfold at3 Post; rw [incE,Equations.zero]; rfl
  have hres := close_rec_local_M (menu $op).entry (menu $op).turn (menu $op).bound (rankPR $contextType)
    Pre Post Z (fun x _ => by
    change BranchAllM (menu $op) x _ _ _
    unfold menu caseList
    let tx := Aperture.PRA.F x
    have tag := tagAt x
    by_cases c0 : Aperture.PRA.head tx = lit 0
    · exact dispatch_hit_all_M (i:=0) (tag.trans c0) rfl (pure_all_M (hq _ _))
    by_cases c1 : Aperture.PRA.head tx = lit 1
    · exact dispatch_hit_all_M (i:=1) (tag.trans c1) rfl (pure_all_M (hq _ _))
    by_cases c2 : Aperture.PRA.head tx = lit 2
    · exact dispatch_hit_all_M (i:=2) (tag.trans c2) rfl (pure_all_M (hq _ _))
    by_cases c3 : Aperture.PRA.head tx = lit 3
    · exact dispatch_hit_all_M (i:=3) (tag.trans c3) rfl (pure_all_M (hq _ _))
    by_cases c4 : Aperture.PRA.head tx = lit 4
    · exact dispatch_hit_all_M (i:=4) (tag.trans c4) rfl (pure_all_M (hq _ _))
    have hnz : tx ≠ Z := fun ez => c0 (by rw [ez,StockPairRaw.head_zero,lit_zero])
    by_cases c5 : Aperture.PRA.head tx = lit 5
    · refine dispatch_hit_all_M (i:=5) (tag.trans c5) rfl ?_
      refine clause_bind_all_M (Mid := fun _ => True) ?_ (fun _ _ => pure_all_M (hq _ _))
      refine invoke_all_M ⟨?_,hp _⟩ (fun _ _ => trivial)
      rw [rankAt,rankAt,Rep_pair_M,Rep_extract_M,Rep_first_M,Rep_ofInput_M,fstPair]
      exact fieldM_lt_any hnz 1
    by_cases c6 : Aperture.PRA.head tx = lit 6
    · refine dispatch_hit_all_M (i:=6) (tag.trans c6) rfl ?_
      refine clause_bind_all_M (Mid := fun _ => True) ?_ (fun _ _ => ?_)
      · refine invoke_all_M ⟨?_,hp _⟩ (fun _ _ => trivial)
        rw [rankAt,rankAt,Rep_pair_M,Rep_extract_M,Rep_first_M,Rep_ofInput_M,fstPair]
        exact fieldM_lt_any hnz 1
      · refine clause_bind_all_M (Mid := fun _ => True) ?_ (fun _ _ => pure_all_M (hq _ _))
        refine clause_before_all_M ?_
        rw [input_fst,fstPair]
        refine invoke_all_M ⟨?_,hp _⟩ (fun _ _ => trivial)
        rw [rankAt,rankAt,Rep_pair_M,Rep_extract_M,Rep_first_M,Rep_ofInput_M,fstPair]
        exact fieldM_lt_any hnz 2
    rcases leOrLt (lit 7 : $modelType) (Aperture.PRA.head tx) with high|low
    · exact dispatch_oob_all_M (by rw [tag]; exact high) (hq _ _)
    obtain ⟨j,hj,eq⟩ := below_lit _ _ low
    have cases' : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 := by omega
    rcases cases' with e|e|e|e|e|e|e <;> subst j <;> contradiction) w (hp _)
  exact hres.1))

theorem ends_total : Total M endRules := by checkTraversal endRules Nat M
theorem expose_total : Total M exposureRules := by checkTraversal exposureRules Bool M

theorem drec_finish (op : Static.DRec.Rules f) (total : Total M op) (d c y : M)
    (loc : BranchAllM (menu op) (pairN d c)
      (fun a => F a <ₚ d) (fun a ans => ans = at1 (Static.DRec.run op).out.pr a)
      (fun out => out = y)) :
    at1 (Static.DRec.run op).out.pr (pairN d c) = y := by
  rw [runAt]
  obtain ⟨out,rfl,hM⟩ := loc.toLocalM (at1 (Static.DRec.run op).out.pr) (fun _ _ => rfl)
  refine (clause_unfold_M (Nat.le_refl _) (hM.weaken (fun a ans ⟨hlt,heq⟩ => ?_) (Nat.le_refl _))).2
  exact ⟨by rw [rankAt,rankAt,fstPair]; exact hlt,total _,(heq.trans (runAt op _)).symm⟩

#print axioms ends_total
#print axioms expose_total
#print axioms drec_finish
end StockSponsor.PRA.Delayed.Paths

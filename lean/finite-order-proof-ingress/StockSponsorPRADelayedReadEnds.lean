import StockSponsorPRADelayedReadJob

/-!
**Search terms** · descriptor recursion | READ endpoints | first branch without subcalls
-/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1300000
set_option maxRecDepth 6000
namespace StockSponsor.PRA.Delayed.Linked
open Aperture.Bridge (PR)
open Aperture.PRA
open StockIndexedUnifiedPRScaffold (lookupPR dropPR tailPR)
open StockModelOrderedCat (size len_map)
open StockModelEmptyGuardRoster (binary_m)
open StockWordFields (nth)
open StockIndexedSourcePRScope (natPR)
open Static (Rep)
open RichGentzen (E Br Line)
open Z3Source (Ctx SortTy NumTm Tm)
open StockNatMatrixCov (NumPlan NatPair)
open Numeric (readName describePR)
attribute [local instance] Classical.propDecidable
variable {M : Type} [Ops M] [Model M]
variable {X : Type} {u : X → Nat} {l : X → Static.Scope} {c : X → Ctx}
variable {t : X → NumTm} {h : X → Tm} {a : X → E} {s : X → SortTy} {C : X → Br}
variable {plan : X → NumPlan} {np : X → NatPair}

open Static.Occurrence (target inferAt)
open StockD4SourceRoofFactor (neg_cons)
open StockD4NominalSourceLegal (nominalScope)
open Closing (inside)
open StockModelCutInference (seqM)
open StockD4OldRootSigned (rootG)

open Static.Provider (make0 make1 make2 make3 make4)
open StockModelSourceSetRefl (rule varCode)
open RelateCodeModel.ReadRank (askJob)
open Static (tick period)
open Static.Relate (clauses)
open Numeric (eqAt)

open Numeric

open Static.Relate (Link)
open RichGentzen (Tree)
variable {b y w : X → E} {rev : X → Bool} {p : X → Tree} {v : X → Link}

open RelateCodeModel (rankPR rawAsk rawMove)
open RelateCodeModel.ReadRank (moveJob desc link child_turn child_rank)
open ReadDispatch (historical)
open Static (Task Clause Calc)
open Static.Relate (readCase opening ask)
set_option maxHeartbeats 400000

open Static (endRules)
open Static.Relate (D Need)
open Aperture.Code (left)

def descTable {J B : Type} [Static.Pack J] [Static.Pack B] {f : D → J → B}
    (op : Static.DRec.Rules f) :=
  Static.dispatch (Static.readTag (left (.proj 0))) [(Static.DRec.readCase op).box,
    (Static.DRec.selfCase op).box,(Static.DRec.termCase op).box,(Static.DRec.linkCase op).box,
    (Static.DRec.diagCase op).box,(Static.DRec.flipCase op).box,(Static.DRec.chainCase op).box]

theorem desc_read {J B : Type} [Static.Pack J] [Static.Pack B] {f : D → J → B}
    (op : Static.DRec.Rules f) (x y c w : M)
    (h : BranchAllM (Static.DRec.readCase op).box (pairN (desc x y) c)
      (fun _ => False) (fun _ _ => True) (fun z => z = w)) :
    at1 (Static.DRec.run op).out.pr (pairN (desc x y) c) = w := by
  let height := (Rep.ofInput (id : D × J → D × J)).first.out
  have e (z : M) : at1 (Static.DRec.run op).out.pr z =
      closeVal (descTable op).entry (descTable op).turn (descTable op).bound height.pr z := by
    unfold Static.DRec.run Static.combine
    exact close_eval _ _ _
  rw [e]
  apply no_calls
  unfold descTable
  refine dispatch_hit_all_M (i:=0) ?_ rfl h
  rw [Closing.readTag_left_M,desc,fieldM_node2_0]

theorem read_ends (x y : M) :
    at1 (Static.DRec.run endRules).out.pr (pairN (desc x y) Z) = pairN x y := by
  apply desc_read
  refine pure_all_M ?_
  erw [Rep_pair_M,Rep_extract_M,Rep_extract_M,Rep_first_M,Rep_ofInput_M,fstPair,
    desc,fieldM_node2_1,fieldM_node2_2]

theorem ends_eval {d : X → D} (h : Rep u d) (x y z : M)
    (e : at1 h.out.pr z = desc x y) :
    at1 h.D_ends.out.pr z = pairN x y := by
  rw [Rep.D_ends,Static.DRec.applyAt,Rep_ofCode_M,Rep_pair_M,e,Rep_K_M,lit_zero,read_ends]

#print axioms desc_read
#print axioms ends_eval
end StockSponsor.PRA.Delayed.Linked

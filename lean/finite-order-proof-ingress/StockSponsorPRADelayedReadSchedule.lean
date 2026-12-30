import StockSponsorPRADelayedReadSet
import StockSponsorPRADelayedExtSetShelterShell

/-!
**Search terms** · set scheduler | directed calls | historical ASK value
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

open StockSetRefutePass (CodeRoof)
open ExtSetShelterShell (afterA leftRoof rightRoof shelter)
open Static (Piece)
variable {j : X → CodeRoof} {m n : X → Piece}

namespace ReadSet

def leftMove (s x y D : M) :=
  let w := pack s x y D
  moveJob s x y (first w) (second w) Z (L w)
def rightMove (s x y D : M) :=
  let w := pack s x y D
  moveJob s x y (first w) (second w) O (R w)

theorem schedule (s x y D : M)
    (hl : readDone (leftMove s x y D)) (hr : readDone (rightMove s x y D)) :
    readDone (askJob (S s) x y D) ∧
    readVal (askJob (S s) x y D) = collect (pack s x y D)
      (readVal (leftMove s x y D)) (readVal (rightMove s x y D)) := by
  let z : Rep (fun w => Static.code (Static.Relate.setIn w))
      (fun w => (SortTy.set w.1,w.2)) := Rep.answer (fun _ => 0) _
  let t : Rep (fun w => Static.code (Static.Relate.setIn w)) (fun w => w.1) :=
    ⟨(z.first.out.minus (Static.K 1)).change (fun _ => Nat.add_sub_cancel _ _)⟩
  let a := z.second.second
  let u := askJob (S s) x y D
  have ht : at1 t.out.pr u = s := by
    unfold t z u
    erw [Calc_change_M,Calc_minus_M,Rep_first_M,Closing.answer_val,Calc_K_M,askJob,rawAsk,
      sndPair,fstPair,show (lit 1 : M) = S Z from rfl,subS,subZ,predS]
    exact fun _ => Nat.add_sub_cancel _ _
  have hd : at1 a.Need_d.out.pr u = desc x y := by
    unfold a z u Rep.Need_d Rep.fieldsNeed
    erw [Rep_first_M,Rep_second_M,Rep_second_M,Closing.answer_val,askJob,rawAsk,sndPair,
      sndPair,sndPair,fstPair]
  have hc : at1 (t.Relate_cover a).out.pr u = pack s x y D := by
    rw [cover_eval _ _ _ _ _ hd,ht]
    unfold a z u Rep.Need_roof Rep.fieldsNeed
    erw [Rep_second_M,Rep_second_M,Rep_second_M,Rep_second_M,Closing.answer_val,askJob,
      rawAsk,sndPair,sndPair,sndPair,sndPair,sndPair]
  have ho : at1 z.second.first.out.pr u = O := by
    unfold z u
    erw [Rep_first_M,Rep_second_M,Closing.answer_val,askJob,rawAsk,sndPair,sndPair,fstPair]
  apply read_finish
  apply ReadDispatch.set_ask
  refine clause_bind_all_M (Mid := fun q => q = readVal (leftMove s x y D)) ?_ ?_
  · refine invoke_all_M ?_ (fun _ e => e.trans ?_)
    · erw [Calc_zip_M,Calc_K_M,Rep_pair_M,Rep_pair_M,Rep_pair_M,left_eval,hd,ht,ho,hc]
      exact ⟨child_rank s x y _ _ Z D _,hl⟩
    · erw [Calc_zip_M,Calc_K_M,Rep_pair_M,Rep_pair_M,Rep_pair_M,left_eval,hd,ht,ho,hc]
      rfl
  intro p hp
  refine clause_bind_all_M (Mid := fun q => q = readVal (rightMove s x y D)) ?_ ?_
  · refine clause_before_all_M ?_
    erw [Calc_fst_M,Calc_input_M,fstPair]
    refine invoke_all_M ?_ (fun _ e => e.trans ?_)
    · erw [Calc_zip_M,Calc_K_M,Rep_pair_M,Rep_pair_M,Rep_pair_M,right_eval,hd,ht,ho,hc]
      exact ⟨child_rank s x y _ _ O D _,hr⟩
    · erw [Calc_zip_M,Calc_K_M,Rep_pair_M,Rep_pair_M,Rep_pair_M,right_eval,hd,ht,ho,hc]
      rfl
  intro q hq
  refine pure_all_M ?_
  erw [collect_eval,Rep_via_M,Calc_before_M]
  simp only [Calc_fst_M,Calc_input_M,fstPair,Rep_via_M,Closing.answer_val,sndPair,hp,hq]
  erw [hc]

#print axioms schedule
end ReadSet
end StockSponsor.PRA.Delayed.Linked

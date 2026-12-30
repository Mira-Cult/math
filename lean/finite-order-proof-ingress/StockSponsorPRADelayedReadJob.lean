import StockSponsorPRADelayedReadLink

/-!
**Search terms** · READ scheduler | MOVE call equation | linear fuel | terminating child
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
set_option maxHeartbeats 180000

def readDone (w : M) := Terminates historical.entry historical.turn historical.bound rankPR w
def readVal (w : M) := closeVal historical.entry historical.turn historical.bound rankPR w

theorem read_finish (w z : M) (h : BranchAllM historical w
    (fun q => at1 rankPR q <ₚ at1 rankPR w ∧ readDone q)
    (fun q r => r = readVal q) (fun r => r = z)) :
    readDone w ∧ readVal w = z := by
  obtain ⟨_,rfl,tree⟩ := h.toLocalM readVal (fun _ _ => rfl)
  exact clause_unfold_M (Nat.le_refl _) (tree.weaken
    (fun q _ ⟨⟨lt,term⟩,e⟩ => ⟨lt,term,e.symm⟩) (Nat.le_refl _))

theorem read_move (s x y a b rev D : M)
    (done : readDone (askJob s a b (readRoof s x y a b D))) :
    readDone (moveJob s x y a b rev D) ∧
    readVal (moveJob s x y a b rev D) =
      openPartM s x y a b rev D (readVal (askJob s a b (readRoof s x y a b D))) := by
  apply read_finish
  apply ReadDispatch.move
  refine clause_bind_all_M (Mid := fun q => q = readVal (askJob s a b (readRoof s x y a b D))) ?_ ?_
  · refine invoke_all_M ?_ (fun q h => h.trans ?_)
    · erw [Calc_zip_M,Calc_K_M,Rep_pair_M,Rep_pair_M,readAsk_eval]
      simp only [Rep.Link_a,Rep.Link_b,Rep.Link_q,Rep.Link_roof,Rep.fieldsLink,
        Rep.first,Rep.second,Rep_extract_M,Closing.answer_val,job_left,job_right,moveJob,rawMove,RelateCodeModel.ReadRank.link,
        fstPair,sndPair,desc,fieldM_node2_1,fieldM_node2_2]
      exact ⟨child_turn s x y a b rev D (readRoof s x y a b D),done⟩
    · erw [Calc_zip_M,Calc_K_M,Rep_pair_M,Rep_pair_M,readAsk_eval]
      simp only [Rep.Link_a,Rep.Link_b,Rep.Link_q,Rep.Link_roof,Rep.fieldsLink,
        Rep.first,Rep.second,Rep_extract_M,Closing.answer_val,job_left,job_right,moveJob,rawMove,RelateCodeModel.ReadRank.link,
        fstPair,sndPair,desc,fieldM_node2_1,fieldM_node2_2]
      rfl
  intro q h
  refine pure_all_M ?_
  erw [readPart_eval]
  simp only [Rep.Link_a,Rep.Link_b,Rep.Link_rev,Rep.Link_roof,Rep.fieldsLink,
    Rep.first,Rep.second,Rep_extract_M,Closing.answer_val,job_left,job_right,moveJob,rawMove,RelateCodeModel.ReadRank.link,
    Rep_via_M,Calc_fst_M,Calc_input_M,fstPair,sndPair,desc,fieldM_node2_1,fieldM_node2_2,h]

#print axioms read_finish
#print axioms read_move
end StockSponsor.PRA.Delayed.Linked

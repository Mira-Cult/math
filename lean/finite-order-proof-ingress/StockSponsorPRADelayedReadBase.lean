import StockSponsorPRADelayedReadFinish
import StockSponsorPRADelayedBodyCheck
import StockSponsorPRAOriginalIndNumberFromStencil
import StockSponsorPRAOriginalIndMoveCloseWord
import StockSponsorPRADelayedExtSetShelterShell

/-!
**Search terms** · EqRefl provider | all-model numeral base | hereditary READ | four remaining providers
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

open Closing (proof Form correct fixed check_clash check_inst check_split check_fresh bound_ok)
open RichGentzen (Line)
variable {line : X → Line}
namespace ReadNat

open Static.IndNumberFrom
open Static.Relate (Aid View)

open StockRawAppend (app app_cons app_zero)

theorem old_ok (x y d D : M) (hx : Stable x) (hy : Stable y)
    (pos : memM (sPosM (isNat x)) D = O) (neg : memM (sNegM (isNat y)) D = O)
    (eq : x ≠ y → d = lnHypM x y ∧ memM (sPosM (eEqM x y)) D = O) :
    treeCheckM (old x d y D) D = O := by
  unfold old
  split
  · subst y
    exact identity_ok (number_safe hx) (Closing.form_number _).2 pos neg
  · rename_i h
    obtain ⟨rfl,mem⟩ := eq h
    exact transfer_ok D x y hx hy pos neg mem

theorem base : ReadSet.Base M := by
  intro x y D hx hy pos neg
  obtain ⟨done,e⟩ := schedule x y D
  refine ⟨done,?_⟩
  rw [eqAt,eq_nat,natEq] at pos neg
  rw [e,output,front,sndPair,complete_pair]
  simp only [apply_cons,apply_nil,wrap_andT,app_cons,app_zero]
  apply check_split pos
  apply check_split (memM_cons_tail (inside ..))
  unfold finish
  apply Closing.check_offer
  · iterate 4 apply memM_cons_tail
    exact neg
  · apply old_ok _ _ _ _ hx hx _ (inside ..) (fun ne => False.elim (ne rfl))
    iterate 3 apply memM_cons_tail
    exact inside ..
  apply Closing.check_offer (inside ..)
  · refine old_ok _ _ _ _ hx hy ?_ (inside ..) ?_
    · iterate 4 apply memM_cons_tail
      exact inside ..
    · intro _
      refine ⟨rfl,?_⟩
      iterate 3 apply memM_cons_tail
      exact inside ..
  · have mem : memM (sPosM (eEqM x y))
        (consN (sNegM (eEqM x y)) (consN (sNegM (eConjM (isNat y) (eEqM x y)))
          (app (G (front x y)) D))) = O := by
      simp only [front,sndPair,app_cons,app_zero]
      iterate 3 apply memM_cons_tail
      exact inside ..
    obtain ⟨ok,ends⟩ := lineCheck_hyp mem
    simp only [front,sndPair,app_cons,app_zero] at ok
    apply Closing.check_equal ok
    rw [ends,fstPair,sndPair]
    exact inside ..

end ReadNat

theorem read_checked (s x y D : M) (hx : Stable x) (hy : Stable y)
    (pos : memM (sPosM (eqAt s x y)) D = O) (neg : memM (sNegM (eqAt s x y)) D = O) :
    treeCheckM (readResult s x y D) D = O :=
  ReadSet.actual ReadNat.base s x y D hx hy pos neg

theorem refl_checked : TreeSound (M:=M) 26 make3.out.pr :=
  reflexivity (ReadSet.higher ReadNat.base)

structure Four (M : Type) [Ops M] [Model M] : Prop where
  comp : TreeSound (M:=M) 23 make0.out.pr
  ext : TreeSound (M:=M) 24 make1.out.pr
  ind : TreeSound (M:=M) 25 make2.out.pr
  subst : TreeSound (M:=M) 27 make4.out.pr

open Aperture.PRA.Object (Derives plain)

theorem afterRefl (theory : ∀ (N : Type) [Ops N] [Model N], Four N) :
    Derives plain [] StockSponsor.PRA.Object.targetMatrix ∧
    Derives plain [] StockSponsor.PRA.Object.orderEmbedMatrix := by
  apply afterNumbers
  intro N _ _
  obtain ⟨c,e,i,s⟩ := theory N
  exact ⟨c,e,i,refl_checked,s⟩

#print axioms ReadNat.base
#print axioms read_checked
#print axioms refl_checked
#print axioms afterRefl
end StockSponsor.PRA.Delayed.Linked

import StockSponsorPRADelayedReadTerms
import StockSponsorPRADelayedExtSetShelterShell

/-!
**Search terms** · hereditary equality reader | legacy ASK budget | all sorts from natural base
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

def Base (M : Type) [Ops M] [Model M] := ∀ x y D : M, Checked Z x y D

theorem unpack (s x y D : M) :
    predicate (pack s x y D) ↔ Checked s x y D := by
  simp only [predicate,level,lhs,rhs,frame,pack,fstPair,sndPair]

theorem next (s x y D : M) (roof : M → M) :
    child roof (pack (S s) x y D) =
      let v := pack s x y D
      pack s (first v) (second v) (readRoof s x y (first v) (second v) (roof v)) := by
  simp only [child,lower,level,lhs,rhs,frame,pack,fstPair,sndPair,predS]

theorem all (base : Base M) (s x y D : M) : Checked s x y D := by
  have rank : Term (level (M:=M)) := by unfold level F; pra_matrix
  apply (unpack ..).mp
  refine binaryQF predicate level (child L) (child R) predicate_qf rank left_term right_term
    ?_ (pack s x y D)
  intro w
  obtain ⟨t,u,v,C,rfl⟩ : ∃ t u v C, w = pack t u v C :=
    ⟨F w,F (G w),F (G (G w)),G (G (G w)),by unfold pack; rw [StockPairRaw.pair_eta,
      StockPairRaw.pair_eta,StockPairRaw.pair_eta]⟩
  by_cases e : t = Z
  · exact fun _ _ => (unpack ..).mpr (e.symm ▸ base u v C)
  rw [← pos e,next,next,unpack,unpack,unpack]
  simp only [level,pack,fstPair]
  exact fun l r => successor _ _ _ _ (l (leR _)) (r (leR _))

theorem actual (base : Base M) (s x y D : M) (hx : Stable x) (hy : Stable y)
    (pos : memM (sPosM (eqAt s x y)) D = O) (neg : memM (sNegM (eqAt s x y)) D = O) :
    treeCheckM (readResult s x y D) D = O := by
  obtain ⟨done,ok⟩ := all base s x y D hx hy pos neg
  have e := close_le_padding historical.entry historical.turn historical.bound rankPR
    (askJob s x y D) _ (RelateCodeModel.ReadRank.budget ..) done
  unfold readResult
  rw [ReadDispatch.entry_eq,ReadDispatch.turn_eq,ReadDispatch.bound_eq]
  unfold desc at e
  rw [e,stateM,sndPair]
  exact ok

theorem higher (base : Base M) : HigherRead M := by
  intro s i D
  exact actual base _ _ _ _ ⟨safe_p ..,lift_p ..⟩ ⟨safe_p ..,lift_p ..⟩

#print axioms all
#print axioms actual
#print axioms higher
end ReadSet
end StockSponsor.PRA.Delayed.Linked

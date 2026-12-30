import StockSponsorPRADelayedReadSchedule
import StockSponsorPRADelayedExtSetShelterShell

/-!
**Search terms** · higher equality | successor step | both recursive roofs | accepted reader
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

def Checked (s x y D : M) :=
  Stable x → Stable y → memM (sPosM (eqAt s x y)) D = O →
    memM (sNegM (eqAt s x y)) D = O →
    readDone (askJob s x y D) ∧ treeCheckM (readVal (askJob s x y D)) D = O

theorem directed (s x y a b rev D : M) (hx : Stable x) (hy : Stable y)
    (ha : Stable a) (hb : Stable b)
    (main : memM (sPosM (eqAt (S s) x y)) D = O)
    (arg : memM (sPosM (if rev = Z then eApM x a else eApM y b)) D = O)
    (goal : memM (sNegM (if rev = Z then eApM y b else eApM x a)) D = O)
    (localEq : memM (sPosM (eqAt s a b)) D = O)
    (ih : Checked s a b (readRoof s x y a b D)) :
    readDone (moveJob s x y a b rev D) ∧
      treeCheckM (complete (readVal (moveJob s x y a b rev D))
        (if rev = Z then trClashM y b else trClashM x a)) D = O := by
  obtain ⟨done,ok⟩ := ih ha hb (by iterate 4 apply memM_cons_tail
                                   exact localEq) (inside ..)
  obtain ⟨fin,e⟩ := read_move s x y a b rev D done
  refine ⟨fin,?_⟩
  rw [e]
  exact openPart_check _ _ _ _ _ _ _ _ hx hy ha hb main ok arg goal

theorem successor (s x y C : M)
    (ihL : let w := pack s x y C
           Checked s (first w) (second w) (readRoof s x y (first w) (second w) (L w)))
    (ihR : let w := pack s x y C
           Checked s (first w) (second w) (readRoof s x y (first w) (second w) (R w))) :
    Checked (S s) x y C := by
  intro hx hy pos neg
  let w := pack s x y C
  have hs : level w = s := fstPair ..
  have hX : lhs w = x := by simp only [lhs,w,pack,sndPair,fstPair]
  have hY : rhs w = y := by simp only [rhs,w,pack,sndPair,fstPair]
  have hC : frame w = C := by simp only [frame,w,pack,sndPair]
  have ha : Stable (first w) := ⟨safe_p ..,lift_p ..⟩
  have hb : Stable (second w) := ⟨safe_p ..,lift_p ..⟩
  have he : equal w = eqAt s (first w) (second w) := by rw [equal,hs]
  have hf : fa w = eApM x (first w) := by rw [fa,hX]
  have hg : gb w = eApM y (second w) := by rw [gb,hY]
  have keep : memM (sPosM (eqAt (S s) x y)) (frame w) = O := hC.symm ▸ pos
  obtain ⟨dl,cl⟩ := directed s x y (first w) (second w) Z (L w) hx hy ha hb
    (by iterate 11 apply memM_cons_tail
        exact keep)
    (by rw [ite_eq_left rfl,← hf]; exact memM_cons_tail (inside ..))
    (by rw [ite_eq_left rfl,← hg]; exact inside ..)
    (by rw [← he]
        iterate 6 apply memM_cons_tail
        exact inside ..) ihL
  obtain ⟨dr,cr⟩ := directed s x y (first w) (second w) O (R w) hx hy ha hb
    (by iterate 11 apply memM_cons_tail
        exact keep)
    (by rw [ite_eq_right oneNeZero,← hg]; exact memM_cons_tail (inside ..))
    (by rw [ite_eq_right oneNeZero,← hf]; exact inside ..)
    (by rw [← he]
        iterate 6 apply memM_cons_tail
        exact inside ..) ihR
  rw [ite_eq_left rfl] at cl
  rw [ite_eq_right oneNeZero] at cr
  obtain ⟨done,e⟩ := schedule s x y C dl dr
  refine ⟨done,?_⟩
  rw [e]
  change treeCheckM (collect w _ _) C = O
  conv => lhs; arg 2; rw [← hC]
  apply ExtSetShelterShell.exact
  · rw [matrix,hC,hs,hX,hY]
    rw [eq_succ] at neg
    exact neg
  · rw [plug_all]; rfl
  · change plugM (second w) Z (plugM (first w) O (matrix w)) = _
    rw [matrix,hs,hX,hY,open_relation _ _ _ _ _ hx hy ha hb,he,hf,hg]
    rfl
  · rw [hY]
    exact cl
  · rw [hX]
    exact cr

#print axioms directed
#print axioms successor
end ReadSet
end StockSponsor.PRA.Delayed.Linked

import StockSponsorPRADelayedReadAll
import StockSponsorPRADelayedExtSetShelterShell

/-!
**Search terms** · induction | legacy numeral guard | identity tree | numberFrom | equality transfer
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

theorem identity_ok {x D : M} (h : Numeric.Safe Z x) (form : Form x)
    (p : memM (sPosM x) D = O) (q : memM (sNegM x) D = O) :
    treeCheckM (proof x Z D) D = O := by
  apply correct _ _ _ form (foldrM_Z ..)
  · rwa [fixed h]
  · rwa [fixed h]

theorem number_safe {x : M} (hx : Stable x) : Numeric.Safe Z (isNat x) := by
  let i := E.conj (E.invariant (.slot 0)) (E.induct (.slot 0))
  let block := Template.shift (Z : M) i
  have st : Numeric.Safe O block :=
    ⟨Template.wf ..,Template.close _ _ 1 (by decide)⟩
  change Numeric.Safe Z (eAllM O (arrM block (eApM (slot 0) (liftSlot x))))
  rw [hx.2]
  exact (st.arr ((safe_literal 0 1 (by decide)).ap (hx.1.mono (leZ O)))).all O

theorem block_ok {w : M} (hw : Stable w) : Numeric.Safe Z (base w) ∧ Form (base w) := by
  have a : Numeric.Safe (lit 2 : M) (slot 1) := safe_literal 1 2 (by decide)
  have b : Numeric.Safe (lit 2 : M) (slot 0) := safe_literal 0 2 (by decide)
  have c : Numeric.Safe (lit 1 : M) (slot 0) := safe_literal 0 1 (by decide)
  have u := hw.1.mono (leZ (lit 2))
  have v := hw.1.mono (leZ (lit 1))
  unfold base inv ind step
  rw [hw.2,hw.2]
  constructor
  · refine Numeric.Safe.conj ?_ ((hw.1.ap stable_zero.1).conj ?_)
    · apply Numeric.Safe.all
      apply Numeric.Safe.all
      exact (a.eq b).arr ((u.ap a).iff (u.ap b))
    · apply Numeric.Safe.all
      exact (v.ap c).arr (v.ap c.succ)
  exact Closing.form_11 _ _
    (Closing.form_12 _ _ (Closing.form_12 _ _ (Closing.form_arr (Closing.form_8 ..)
      (Closing.form_iff (Closing.form_9 ..) (Closing.form_9 ..)))))
    (Closing.form_11 _ _ (Closing.form_9 ..)
      (Closing.form_12 _ _ (Closing.form_arr (Closing.form_9 ..) (Closing.form_9 ..))))

def closeMove (w x y d : M) := complete (movePart w x y d Z) (trClashM w y)

theorem close_line (w x y d D : M) (hw : Stable w) (hx : Stable x) (hy : Stable y)
    (main : memM (sPosM (inv w)) D = O) (arg : memM (sPosM (eApM w x)) D = O)
    (goal : memM (sNegM (eApM w y)) D = O) (eq : lineCheckM d D = O ∧ lineEndsM d = pairN x y) :
    treeCheckM (closeMove w x y d) D = O := by
  have h := movePart_ok w x y d D (trClashM w y) hw hx.1 hy.1 main arg
    eq.1 eq.2
  simpa only [closeMove,movePart,complete_pair] using h.2.2 (check_clash h.2.1 (h.1.mem goal))

theorem close_ok (w x y D : M) (hw : Stable w) (hx : Stable x) (hy : Stable y)
    (main : memM (sPosM (inv w)) D = O) (arg : memM (sPosM (eApM w x)) D = O)
    (goal : memM (sNegM (eApM w y)) D = O) (eq : memM (sPosM (eEqM x y)) D = O) :
    treeCheckM (closeMove w x y (lnHypM x y)) D = O := by
  exact close_line _ _ _ _ _ hw hx hy main arg goal (lineCheck_hyp eq)

def guardRoof (g a D : M) :=
  consN (sNegM g) (consN (sNegM (eConjM g (eNegM a))) (consN (sPosM (arrM g a)) D))

def transfer (D x y d : M) :=
  let w := ePM O (brRoofM D)
  let g := base w
  let m := eApM w y
  let H := consN (sPosM (inv w)) (consN (sPosM (ind w))
    (rightF g m (consN (sNegM (arrM g m)) D)))
  let a := eApM w x
  trFreshM O (testBody y) (brRoofM D) (impF g m (trAndTM (inv w) (ind w)
    (trAllTM O (testBody x) w (applyT g a (proof g Z (guardRoof g a H)) (closeMove w x y d)))))

theorem transfer_line (D x y d : M) (hx : Stable x) (hy : Stable y)
    (pos : memM (sPosM (isNat x)) D = O) (neg : memM (sNegM (isNat y)) D = O)
    (eq : lineCheckM d D = O ∧ lineEndsM d = pairN x y) :
    treeCheckM (transfer D x y d) D = O := by
  let w := ePM O (brRoofM D)
  have hw : Stable w := ⟨safe_p ..,lift_p ..⟩
  rw [outer] at pos neg
  apply check_fresh neg (bound_ok neg)
  rw [test_stable _ _ hy hw]
  apply right_ok _ _ _ _ (inside ..)
  apply check_split (memM_cons_tail (inside ..))
  apply check_inst _ ((termOkM_iff ..).mpr hw.1)
  · rw [test_stable _ _ hx hw]
    apply use_imp (inside ..)
    · apply identity_ok (block_ok hw).1 (block_ok hw).2 _ (inside ..)
      iterate 6 apply memM_cons_tail
      exact inside ..
    · apply close_line _ _ _ _ _ hw hx hy
      · iterate 4 apply memM_cons_tail
        exact inside ..
      · exact inside ..
      · iterate 6 apply memM_cons_tail
        exact inside ..
      · refine ⟨?_,eq.2⟩
        iterate 11 apply lineCheckM_cons_C
        exact eq.1
  · iterate 7 apply memM_cons_tail
    exact pos

theorem transfer_ok (D x y : M) (hx : Stable x) (hy : Stable y)
    (pos : memM (sPosM (isNat x)) D = O) (neg : memM (sNegM (isNat y)) D = O)
    (eq : memM (sPosM (eEqM x y)) D = O) :
    treeCheckM (transfer D x y (lnHypM x y)) D = O := by
  exact transfer_line _ _ _ _ hx hy pos neg (lineCheck_hyp eq)

#print axioms transfer_line
#print axioms number_safe
#print axioms transfer_ok
end ReadNat
end StockSponsor.PRA.Delayed.Linked

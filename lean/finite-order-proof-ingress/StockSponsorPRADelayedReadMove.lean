import StockSponsorPRADelayedReadOpen

/-!
**Search terms** · legacy MOVE | two universal instantiations | directed biconditional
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

open Closing (check_inst check_clash check_split)

def readAt (s x y a b D : M) :=
  consN (sPosM (arrM (eqAt s a b) (iffM (eApM x a) (eApM y b))))
    (consN (sPosM (eAllM s (plugM a O (relMatrix s x y)))) D)

def readRoof (s x y a b D : M) :=
  let z := eqAt s a b
  let I := iffM (eApM x a) (eApM y b)
  consN (sNegM z) (consN (sNegM (eConjM z (eNegM I))) (readAt s x y a b D))

def methodM (x a y b D : M) :=
  let l := eApM x a
  let r := eApM y b
  pairN (consN (node1M 0 (eConjM l (eNegM r)))
    (consN (node3M 3 l (eNegM r) (trClashM x a)) (consN (node1M 1 r) Z)))
    (rightT l r D)

noncomputable def useIffM (z x a y b rev D p : M) :=
  let f := arrM (eApM x a) (eApM y b)
  let g := arrM (eApM y b) (eApM x a)
  let I := eConjM f g
  let R := consN (sPosM f) (consN (sPosM g) (rightT z I D))
  let trail := if rev = Z then methodM x a y b R else methodM y b x a R
  pairN (consN (node1M 0 (eConjM z (eNegM I))) (consN (node3M 3 z (eNegM I) p)
    (consN (node1M 1 I) (consN (node2M 2 f g) (F trail))))) (G trail)

noncomputable def openPartM (s x y a b rev D p : M) :=
  let m := relMatrix s x y
  let r := useIffM (eqAt s a b) x a y b rev (readAt s x y a b D) p
  pairN (consN (node3M 4 s (eAllM s m) a)
    (consN (node3M 4 s (plugM a O m) b) (F r))) (G r)

theorem openPart_check (s x y a b rev D p : M) (hx : Stable x) (hy : Stable y)
    (ha : Stable a) (hb : Stable b)
    (main : memM (sPosM (eqAt (S s) x y)) D = O)
    (child : treeCheckM p (readRoof s x y a b D) = O)
    (arg : memM (sPosM (if rev = Z then eApM x a else eApM y b)) D = O)
    (goal : memM (sNegM (if rev = Z then eApM y b else eApM x a)) D = O) :
    treeCheckM (complete (openPartM s x y a b rev D p)
      (if rev = Z then trClashM y b else trClashM x a)) D = O := by
  rw [eq_succ] at main
  change memM (sPosM (eAllM s (eAllM s (relMatrix s x y)))) D = O at main
  unfold openPartM useIffM
  simp only [fstPair,complete_pair,apply_cons,wrap_allT,wrap_notT,wrap_andF,wrap_notF,wrap_andT]
  apply check_inst main ((termOkM_iff ..).mpr ha.1)
  rw [plug_all]
  apply check_inst (inside ..) ((termOkM_iff ..).mpr hb.1)
  change treeCheckM _ (consN (sPosM (plugM b Z (plugM a O (relMatrix s x y)))) _) = O
  rw [open_relation _ _ _ _ _ hx hy ha hb]
  apply use_imp (inside ..) child
  apply check_split (inside ..)
  by_cases h : rev = Z <;>
    simp only [h,ite_true,ite_false,methodM,fstPair,apply_cons,apply_nil,wrap_notT,
      wrap_andF,wrap_notF] at arg goal ⊢
  · apply use_imp (inside ..)
    · apply check_clash _ (inside ..)
      repeat first | exact arg | apply memM_cons_tail
    · apply check_clash (inside ..)
      repeat first | exact goal | apply memM_cons_tail
  · apply use_imp (memM_cons_tail (inside ..))
    · apply check_clash _ (inside ..)
      repeat first | exact arg | apply memM_cons_tail
    · apply check_clash (inside ..)
      repeat first | exact goal | apply memM_cons_tail

#print axioms openPart_check
end StockSponsor.PRA.Delayed.Linked

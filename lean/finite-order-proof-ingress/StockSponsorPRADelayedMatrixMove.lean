import StockSponsorPRADelayedMatrixArithmeticOK
/-!
**Search terms** · EqSubst | arithmetic matrix | membership covariance | two instantiations | EqSubst matrix
-/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1600000
namespace StockSponsor.PRA.Delayed.Covariance
open Aperture.Bridge (PR)
open Aperture.PRA
open Anchored (mapAtM mapAt_length mapAt_lookup)
open StockModelOrderedCat (size size_cons size_zero)
open StockIndexedUnifiedPRScaffold (lookupPR)
open StockIndexedUnifiedPRRawPaintRows (mapVec)
open Static (Rep Pack code)
open Z3Source (SortTy Ctx)
open StockNatMatrixCov (GuardCell)
open Numeric (readName read_eval getD_val)
variable {M : Type} [Ops M] [Model M]
variable {X A B : Type} {u : X → Nat} {l : X → Static.Scope} {r : X → RichGentzen.Br}
variable {c : X → Ctx} {n : X → Nat}
attribute [local instance] Classical.propDecidable

open Linked (Keeps)
variable {gs : X → List GuardCell}

open Numeric
open RichGentzen (E)
open Roster (Visible)
variable {m n' : X → E} {t : X → SortTy}

open Linked (Terms planSource decode_hit planCell planName variablePR variable_val lookup_hit
  pairTree planLink bounded_describe descriptor read_value depth_rec)
open StockIndexedSourcePRScope (natPR)
open StockNatMatrixCov (NumPlan Basis Cell NatPair)
open Z3Source (NumTm)
open RichGentzen (Line Br)
open Static.Matrix (View)
open StockModelEmptyGuardRoster (binary_m)
variable {v : X → View} {flag : X → Bool} {num : X → NumTm} {plan : X → NumPlan}

open StockD4OldRootSigned (cons_lit named_lit)
open StockIndexedSourcePRScope (srcField srcTag testTag)
open StockIndexedUnifiedPRTableAt (tableAt)
open StockWordFields (const_model)
open StockLegacyInitGate (equalEval)
open Static.NumFold (step)
open Linked (termRow)

variable {num' : X → NumTm} {flag' : X → Bool} {line : X → Line}
open Linked (pair_eval pair_checked numeral_eval keeps_self terms)

variable {C H x y w a b d e : M} {P : M → Prop}

open RichGentzen (Tree)
open Linked (readAt readRoof openPartM complete openPart_check applyT rel_eval relMatrix complete_pair apply_cons apply_nil wrap_allT wrap_notT wrap_andF wrap_notF wrap_andT)
open Closing (Tree_notT_val Tree_notF_val Tree_andF_val Tree_andT_val Tree_allT_val Tree_clash_val)
variable {tree tree' : X → Tree}

theorem imp_val (p : Rep u m) (q : Rep u n') (l : Rep u tree) (r : Rep u tree') (z : M) :
    at1 (p.StockPALeavesSymbolicThree_impT q l r).out.pr z =
      applyT (at1 p.out.pr z) (at1 q.out.pr z) (at1 l.out.pr z) (at1 r.out.pr z) := by
  unfold Rep.StockPALeavesSymbolicThree_impT
  simp only [id,Tree_notT_val,Tree_notF_val,Tree_andF_val,Rep_E_neg_M,Rep_E_conj_M]
  rfl

theorem body_val (s : Rep u t) (p : Rep u m) (z : M) :
    at1 (s.StockEqSubstRealClass_pairBody p).out.pr z =
      relMatrix (at1 s.out.pr z) (at1 p.out.pr z) (at1 p.out.pr z) :=
  rel_eval s p p z

theorem left_val (p : Rep u m) (q : Rep u n') (g : Rep u r) (z : M) :
    at1 (p.StockPALeavesSymbolicThree_leftT q g).out.pr z =
      consN (sNegM (at1 p.out.pr z))
        (consN (sNegM (eConjM (at1 p.out.pr z) (eNegM (at1 q.out.pr z)))) (at1 g.out.pr z)) := by
  unfold Rep.StockPALeavesSymbolicThree_leftT
  simp only [id,Rep_cons_M,Rep_Signed_neg_M,Rep_E_neg_M,Rep_E_conj_M]

def move (R x y t : M) :=
  let m := relMatrix Z R R
  let a := eApM R x
  let b := eApM R y
  let f := arrM a b
  let g := arrM b a
  trAllTM Z (eAllM Z m) x (trAllTM Z (plugM x O m) y
    (applyT (eqAt Z x y) (eConjM f g) t
      (node3M 6 f g (applyT a b (trClashM R x) (trClashM R y)))))

theorem move_ok (R x y C t : M) (hr : Stable R) (hx : Stable x) (hy : Stable y)
    (main : memM (sPosM (eqAt O R R)) C = O) (own : Signed (eApM R x) (eApM R y) C)
    (child : treeCheckM t (readRoof Z R R x y C) = O) :
    treeCheckM (move R x y t) C = O := by
  have h := openPart_check Z R R x y Z C t hr hr hx hy main child
    (by rw [ite_eq_left rfl]; exact own.1) (by rw [ite_eq_left rfl]; exact own.2)
  simp only [openPartM,Linked.useIffM,ite_true,Linked.methodM,fstPair,complete_pair,
    apply_cons,apply_nil,wrap_allT,wrap_notT,wrap_andF,wrap_notF,wrap_andT] at h
  exact h

theorem stable_digits (b : M) (s : StableScope b) : ∀ w, Stable (numeral b w) := by
  apply strongQF
  · unfold Stable Numeric.Safe wfEM closedEM liftSlot numeral number pairN tri; pra_matrix
  intro w ih
  by_cases h : w = Z
  · rw [h,num_empty]; exact s _ _
  have l := ih _ (fieldM_lt_any h 1)
  have r := ih _ (fieldM_lt_any h 2)
  rw [num_step _ _ h]
  split
  · exact s _ _
  split
  · exact stable_zero
  split
  · exact l.succ
  split
  · exact l.add r
  exact l.mul r

theorem real_val (z : M) :
    at1 (Rep.SortTy_real (u:=u)).out.pr z = O := by
  rw [Rep.SortTy_real,Rep.fixed,Calc_K_M]
  rfl

#print axioms move_ok
#print axioms stable_digits
end StockSponsor.PRA.Delayed.Covariance

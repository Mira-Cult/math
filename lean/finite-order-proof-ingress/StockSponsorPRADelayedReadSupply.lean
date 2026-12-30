import StockSponsorPRADelayedReadTransfer
import StockSponsorPRAOriginalIndNumberFromStencil
import StockSponsorPRAOriginalIndMoveCloseWord
import StockSponsorPRADelayedExtSetShelterShell

/-!
**Search terms** · NumberFrom stencil | actual transfer tree | legacy supply | old identity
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

theorem move_eval (q : Rep u w) (h : Rep u a) (k : Rep u b) (d : Rep u line) (z : M) :
    at1 (q.StockPALeavesSymbolicThree_moveClose h k d).out.pr z =
      closeMove (at1 q.out.pr z) (at1 h.out.pr z) (at1 k.out.pr z) (at1 d.out.pr z) := by
  rw [IndMoveClose.actualWord,matrix_eval]
  simp only [closeMove,movePart,complete_pair,apply_cons,apply_nil,wrap_allT,wrap_notT,
    wrap_andF,wrap_notF,wrap_andT]
  rfl

theorem floor_eval (h : Rep u a) (k : Rep u b) (c : Rep u C) (z : M) :
    at1 (h.StockPALeavesSymbolicThree_leftT k c).out.pr z =
      consN (sNegM (at1 h.out.pr z)) (consN (sNegM (eConjM (at1 h.out.pr z)
        (eNegM (at1 k.out.pr z)))) (at1 c.out.pr z)) := by
  change at1 (h.Signed_neg.cons ((h.E_conj k.E_neg).Signed_neg.cons c)).out.pr z = _
  simp only [Rep_cons_M,Rep_Signed_neg_M,Rep_E_conj_M,Rep_E_neg_M]

theorem transfer_eval (c : Rep u C) (h : Rep u a) (k : Rep u b) (d : Rep u line) (z : M) :
    at1 (c.StockPALeavesSymbolicThree_numberFrom h k d).out.pr z =
      transfer (at1 c.out.pr z) (at1 h.out.pr z) (at1 k.out.pr z) (at1 d.out.pr z) := by
  rw [originalNumberFromWord]
  simp only [oldIdentity,identityFloor,offered,collar,methods,tester,oldMove,
    Closing.Tree_fresh_val,impF_eval,Closing.Tree_andT_val,Closing.Tree_allT_val,
    IndMoveClose.actualImpT,Pin.identity_val,floor_eval,move_eval,Rep_E_p_M,rep_bound,
    test_eq,Rep_K_M,Rep_E_conj_M,inv_eq,ind_eq,Rep_E_ap_M,Rep_cons_M,Rep_Signed_pos_M,
    Rep_Signed_neg_M,rightF_eval,arr_rep]
  rfl

noncomputable def old (x d y C : M) :=
  if x = y then proof (isNat y) Z C else transfer C x y d

theorem old_eval (h : Rep u a) (d : Rep u line) (k : Rep u b) (c : Rep u C) (z : M) :
    at1 (h.Relate_useOld d k c).out.pr z =
      old (at1 h.out.pr z) (at1 d.out.pr z) (at1 k.out.pr z) (at1 c.out.pr z) := by
  change at1 (h.ifE k (k.E_number.StockCanonicalSpec_identity c)
    (c.StockPALeavesSymbolicThree_numberFrom h k d)).out.pr z = _
  unfold Rep.ifE Rep.pick
  rw [Calc_change_M,Calc_pick_M,Pin.identity_val,isNat_eval,transfer_eval]
  rfl

theorem supply_eval {v : X → Aid} (p : Rep u v) (k : Rep u b) (c : Rep u C)
    (x d z : M) (e : at1 p.out.pr z = pairN x (pairN d Z)) :
    at1 (p.Relate_supply k c).out.pr z = old x d (at1 k.out.pr z) (at1 c.out.pr z) := by
  change at1 (p.second.second.isSome.ifBit
    ((p.second.second.getD Rep.Term_zero).Numerals_number c)
    (p.first.Relate_useOld p.second.first k c)).out.pr z = _
  rw [bit_eval,old_eval]
  unfold Rep.isSome
  rw [Calc_change_M,Calc_pick_M,Calc_K_M,Calc_K_M]
  simp only [Rep_first_M,Rep_second_M,e,fstPair,sndPair,lit_zero,ite_true]

#print axioms transfer_eval
#print axioms supply_eval
end ReadNat
end StockSponsor.PRA.Delayed.Linked

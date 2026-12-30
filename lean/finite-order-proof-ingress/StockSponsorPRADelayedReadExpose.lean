import StockSponsorPRADelayedReadSupply
import StockSponsorPRAOriginalIndNumberFromStencil
import StockSponsorPRAOriginalIndMoveCloseWord
import StockSponsorPRADelayedExtSetShelterShell

/-!
**Search terms** · legacy READ | exposed numeral supports | descriptor leaf | signed hypothesis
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

def front (x y : M) :=
  let n := isNat x
  let m := isNat y
  let e := eEqM x y
  pairN (consN (node2M 2 n (eConjM m e)) (consN (node2M 2 m e) Z))
    (consN (sPosM m) (consN (sPosM e) (consN (sPosM n) (consN (sPosM (eConjM m e)) Z))))

def supports (x y : M) :=
  pairN (pairN x (pairN (lnReflM x) Z))
    (pairN (pairN x (pairN (lnHypM x y) Z)) (lnHypM x y))

theorem old_word (p : Rep u a) (d : Rep u line) (z : M) :
    at1 (p.Relate_old d).out.pr z = pairN (at1 p.out.pr z) (pairN (at1 d.out.pr z) Z) := by
  change at1 (p.pair (d.pair (Rep.none (A:=Static.Numerals.Term)))).out.pr z = _
  rw [Rep_pair_M,Rep_pair_M,Rep.none,Calc_K_M,lit_zero]

theorem exposed (l : Rep u rev) (p : Rep u a) (q : Rep u b) (z : M) (h : at1 l.out.pr z = O) :
    at1 (l.Relate_exposed p q).out.pr z = pairN
      (front (at1 p.out.pr z) (at1 q.out.pr z)) (supports (at1 p.out.pr z) (at1 q.out.pr z)) := by
  let n := p.E_number
  let m := q.E_number
  let e := p.E_eq q
  let v := m.E_conj e
  let caps := (n.Cap_andT v).cons ((m.Cap_andT e).cons Rep.nil)
  let C := m.Signed_pos.cons (e.Signed_pos.cons (n.Signed_pos.cons (v.Signed_pos.cons Rep.nil)))
  let r := l.ifBit (p.Relate_old (p.Line_hyp q)) (q.Relate_old q.Line_refl)
  change at1 ((caps.pair C).pair ((p.Relate_old p.Line_refl).pair (r.pair (p.Line_hyp q)))).out.pr z = _
  unfold caps C r v e m n
  simp only [Rep_pair_M,Rep_cons_M,cap_andT,Rep_nil_M,Rep_Signed_pos_M,Rep_E_conj_M,
    Rep_E_eq_M,isNat_eval,bit_eval,h,ite_eq_right oneNeZero,old_word,Closing.Line_hyp_val]
  rw [Rep.Line_refl,args1_M]
  rfl

theorem expose_read (x y : M) :
    at1 (Static.DRec.run Static.exposureRules).out.pr (pairN (desc x y) O) =
      pairN (front x y) (supports x y) := by
  apply desc_read
  refine pure_all_M ?_
  erw [exposed]
  · simp only [Rep_extract_M,Rep_first_M,Rep_ofInput_M,fstPair,desc,fieldM_node2_1,fieldM_node2_2]
  · rw [Rep_second_M,Rep_ofInput_M,sndPair]

theorem show_read {d : X → D} (p : Rep u d) (l : Rep u rev) (x y z : M)
    (hd : at1 p.out.pr z = desc x y) (hl : at1 l.out.pr z = O) :
    at1 (p.Relate_showNat l).out.pr z = pairN (front x y) (supports x y) := by
  rw [Rep.Relate_showNat,Static.DRec.applyAt,Rep_ofCode_M,Rep_pair_M,hd,hl,expose_read]

#print axioms exposed
#print axioms show_read
end ReadNat
end StockSponsor.PRA.Delayed.Linked

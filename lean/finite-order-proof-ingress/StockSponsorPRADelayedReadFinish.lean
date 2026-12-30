import StockSponsorPRADelayedReadExpose
import StockSponsorPRAOriginalIndNumberFromStencil
import StockSponsorPRAOriginalIndMoveCloseWord
import StockSponsorPRADelayedExtSetShelterShell

/-!
**Search terms** · natural ASK | exposure continuation | original numeral comparison | no calls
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

noncomputable def finish (x y H : M) :=
  let n := isNat x
  let m := isNat y
  let e := eEqM x y
  trAndFM n (eConjM m e) (old x (lnReflM x) x (consN (sNegM n) H))
    (trAndFM m e (old x (lnHypM x y) y (consN (sNegM m)
      (consN (sNegM (eConjM m e)) H))) (trClashEM (lnHypM x y)))

theorem finish_eval {v : X → View} (g : Rep u rev) (p : Rep u a) (q : Rep u b)
    (c : Rep u C) (r : Rep u v) (x y z : M)
    (hg : at1 g.out.pr z = Z) (hv : at1 r.out.pr z = supports x y)
    (hp : at1 p.out.pr z = x) (hq : at1 q.out.pr z = y) :
    at1 (g.Relate_finish p q c r).out.pr z = finish x y (at1 c.out.pr z) := by
  let n := p.E_number
  let m := q.E_number
  let e := p.E_eq q
  let a := r.first.Relate_supply p (n.Signed_neg.cons c)
  let b := r.second.first.Relate_supply q (m.Signed_neg.cons ((m.E_conj e).Signed_neg.cons c))
  change at1 (g.ifBit (r.second.first.Relate_supply q c)
    (n.Tree_andF (m.E_conj e) a (m.Tree_andF e b r.second.second.Tree_clashE))).out.pr z = _
  unfold a b e m n
  have h₁ : at1 r.first.out.pr z = pairN x (pairN (lnReflM x) Z) := by
    rw [Rep_first_M,hv,supports,fstPair]
  have h₂ : at1 r.second.first.out.pr z = pairN x (pairN (lnHypM x y) Z) := by
    rw [Rep_first_M,Rep_second_M,hv,supports,sndPair,fstPair]
  rw [bit_eval,hg,ite_eq_left rfl,Closing.Tree_andF_val,Closing.Tree_andF_val,
    supply_eval _ _ _ _ _ _ h₁,supply_eval _ _ _ _ _ _ h₂]
  simp only [Closing.Tree_clashE_val,Rep_second_M,hv,supports,sndPair,Rep_cons_M,Rep_Signed_neg_M,
    Rep_E_conj_M,Rep_E_eq_M,isNat_eval,hp,hq]
  rfl

noncomputable def output (x y D : M) :=
  complete (front x y) (finish x y (app (G (front x y)) D))

theorem nat_eval {d : X → D} {g : X → Bool} (l : Rep u rev) (f : Rep u g) (h : Rep u d)
    (c : Rep u C) (x y z : M) (hl : at1 l.out.pr z = O) (hf : at1 f.out.pr z = Z)
    (hd : at1 h.out.pr z = desc x y) :
    at1 (l.Relate_nat f h c).out.pr z = output x y (at1 c.out.pr z) := by
  have he := show_read h l x y z hd hl
  have ends := Linked.ends_eval h x y z hd
  unfold Rep.Relate_nat
  dsimp only
  rw [complete_eval,finish_eval _ _ _ _ _ x y z hf]
  · simp only [Rep_append_M,Rep_second_M,Rep_first_M,he,fstPair]
    rfl
  · rw [Rep_second_M,he,sndPair]
  · rw [Rep_first_M,ends,fstPair]
  · rw [Rep_second_M,ends,sndPair]

theorem schedule (x y D : M) :
    readDone (askJob Z x y D) ∧ readVal (askJob Z x y D) = output x y D := by
  apply read_finish
  apply ReadDispatch.nat_ask
  refine pure_all_M ?_
  erw [nat_eval _ _ _ _ x y]
  all_goals
    simp only [Rep.Need_roof,Rep.Need_d,Rep.Need_good,Rep.fieldsNeed,Rep.first,Rep.second,
      job_left,job_right,Closing.answer_val,askJob,rawAsk,fstPair,sndPair]

#print axioms finish_eval
#print axioms schedule
end ReadNat
end StockSponsor.PRA.Delayed.Linked

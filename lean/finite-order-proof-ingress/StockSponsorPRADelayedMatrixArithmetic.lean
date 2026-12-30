import StockSponsorPRADelayedMatrixConnect
import StockSponsorPRADelayedMatrixAnchor
/-!
**Search terms** · induction | EqSubst | arithmetic matrix | arithmetic EqSubst | Matrix.plan | actual pairTree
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

variable {P : M → Prop}

theorem matrix_pair (p : Rep u v) (a : Rep u num) (b : Rep u num')
    (g : Rep u r) (d : Rep u line) (l : Rep u flag) (k : Rep u flag') (z C : M)
    (h : LowDigits (at1 p.out.pr z) C (at1 a.out.pr z))
    (j : LowDigits (at1 p.out.pr z) C (at1 b.out.pr z))
    (clean : Clean (at1 p.out.pr z)) (hp : QF P) (rows : Terms C P) :
    let v := at1 p.out.pr z
    let x := numeral (side v (at1 l.out.pr z)) (at1 a.out.pr z)
    let y := numeral (side v (at1 k.out.pr z)) (at1 b.out.pr z)
    ∃ i j, Provides P x i ∧ Provides P y j ∧
    at1 (g.NatPair_mk (p.Matrix_plan g a l) (p.Matrix_plan g b k) d).Provider_pair.out.pr z =
      pairTree (at1 g.out.pr z) i j (at1 d.out.pr z) := by
  intro v x y
  let L := p.Matrix_plan g a l
  let R := p.Matrix_plan g b k
  let q := g.NatPair_mk L R d
  have e : at1 q.fieldsNatPair.out.pr z = pairN (at1 g.out.pr z) (pairN (at1 L.out.pr z)
      (pairN (at1 R.out.pr z) (at1 d.out.pr z))) := by
    unfold q Rep.fieldsNatPair Rep.NatPair_mk
    rw [Rep_pair_M,Rep_pair_M,Rep_pair_M]
  refine ⟨at1 q.NatPair_l.Provider_link.out.pr z,at1 q.NatPair_r.Provider_link.out.pr z,
    matrix_supply _ p g a l z ?_ h clean hp rows,matrix_supply _ p g b k z ?_ j clean hp rows,?_⟩
  · rw [Rep.NatPair_l,Rep_first_M,Rep_second_M,e,sndPair,fstPair]
  · rw [Rep.NatPair_r,Rep_first_M,Rep_second_M,Rep_second_M,e,sndPair,sndPair,fstPair]
  change at1 q.Provider_pair.out.pr z = _
  rw [pair_eval,Rep.NatPair_roof,Rep.NatPair_line,Rep_first_M,Rep_second_M,Rep_second_M,Rep_second_M,
      e,fstPair,sndPair,sndPair,sndPair]

theorem arithmetic_val (p : Rep u v) (a : Rep u num) (b : Rep u num') (g : Rep u r)
    (z C : M) (h : LowDigits (at1 p.out.pr z) C (at1 a.out.pr z))
    (j : LowDigits (at1 p.out.pr z) C (at1 b.out.pr z))
    (clean : Clean (at1 p.out.pr z)) (hp : QF P) (rows : Terms C P) :
    let v := at1 p.out.pr z
    let x := numeral (lscope v) (at1 a.out.pr z)
    let y := numeral (lscope v) (at1 b.out.pr z)
    let d := lnTransM (lnSymM (at2 (lines p) (at1 a.out.pr z) z))
      (lnTransM (lnHypM x y) (at2 (lines p) (at1 b.out.pr z) z))
    ∃ i j, Provides P (numeral (rscope v) (at1 a.out.pr z)) i ∧
      Provides P (numeral (rscope v) (at1 b.out.pr z)) j ∧
    at1 (p.Matrix_arithmetic a b g).out.pr z =
      wrap x y (pairTree (unpack x y (at1 g.out.pr z)) i j d) := by
  intro v x y d
  let l := p.View_l.Scope_numeral a
  let m := p.View_l.Scope_numeral b
  let D := l.Provider_unpack m g
  let e := (p.Matrix_line a).Line_sym.Line_trans ((l.Line_hyp m).Line_trans (p.Matrix_line b))
  let q := D.NatPair_mk (p.Matrix_plan D a Rep.Bool_true) (p.Matrix_plan D b Rep.Bool_true) e
  obtain ⟨i,j',li,rj,word⟩ := matrix_pair p a b D e Rep.Bool_true Rep.Bool_true z C h j clean hp rows
  simp only [side,Rep.Bool_true,Calc_K_M,lit_one,ite_eq_right oneNeZero] at li rj
  refine ⟨i,j',li,rj,?_⟩
  change at1 (l.Provider_wrap m q.Provider_pair).out.pr z = _
  unfold q
  rw [wrap_val,word]
  simp only [D,l,m,e,unpack_val,numeral_eval,left,Rep.Line_trans,Rep.Line_sym,Rep.Line_hyp]
  erw [args2_M,args1_M,args2_M,args2_M,lines_eval,lines_eval,numeral_eval,numeral_eval,left]
  rfl

#print axioms matrix_pair
#print axioms arithmetic_val
end StockSponsor.PRA.Delayed.Covariance

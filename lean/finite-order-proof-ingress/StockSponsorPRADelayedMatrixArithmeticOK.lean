import StockSponsorPRADelayedMatrixArithmetic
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

variable {C H x y w a b d e : M} {P : M → Prop}

theorem Connect.sym (h : Connect C x y d) : Connect C y x (lnSymM d) := by
  obtain ⟨v,m⟩ := lineCheck_sym _ _ h.1
  rw [h.2,fstPair,sndPair] at m
  exact ⟨v,m⟩

theorem Connect.trans (h : Connect C x y d) (j : Connect C y w e) :
    Connect C x w (lnTransM d e) := by
  obtain ⟨v,m⟩ := lineCheck_trans _ _ _ h.1 j.1 (by rw [h.2,j.2,fstPair,sndPair])
  rw [h.2,j.2,fstPair,sndPair] at m
  exact ⟨v,m⟩

theorem Connect.weaken (h : Connect C x y d) (j : Keeps C H) : Connect H x y d :=
  ⟨line_weaken j _ h.1,h.2⟩

theorem LowDigits.left (h : LowDigits w C a)
    (self : ∀ i, i <ₚ at1 natPR a → Literal w i) (u : Clean w) (hp : QF P) (r : Terms C P) :
    P (at2 descriptor a (lscope w)) := by
  apply described r hp _ (at1 natPR a) (fun s i => stored_read _ s i u.1) _ _ (leR _)
  intro i lt
  have e := ((h.2 _ lt h.1).1 rfl).2.1.2.2
  rw [(self _ lt).1,basis,sndPair,fstPair] at e; exact e

theorem LowDigits.right (h : LowDigits w C a)
    (self : ∀ i, i <ₚ at1 natPR a → Literal w i) (u : Clean w) (hp : QF P) (r : Terms C P) :
    P (at2 descriptor a (rscope w)) := by
  apply described r hp _ (at1 natPR a) (fun s i => stored_read _ s i u.2) _ _ (leR _)
  intro i lt
  have e := ((h.2 _ lt h.1).1 rfl).2.2.1.2.2
  rw [(self _ lt).2,basis,sndPair,fstPair] at e; exact e

theorem LowDigits.connection (p : Rep u v) (z : M) (h : LowDigits (at1 p.out.pr z) C a) :
    Connect C (numeral (lscope (at1 p.out.pr z)) a) (numeral (rscope (at1 p.out.pr z)) a)
      (at2 (lines p) a z) := connected p z C _ h.1 h.2 _ (leR _)

theorem unpack_keeps (x y C : M) : Keeps C (unpack x y C) := by
  iterate 4 apply Keeps.push
  exact keeps_self _

theorem arithmetic_ok (p : Rep u v) (a : Rep u num) (b : Rep u num') (g : Rep u r) (z : M)
    (h : LowDigits (at1 p.out.pr z) (at1 g.out.pr z) (at1 a.out.pr z))
    (j : LowDigits (at1 p.out.pr z) (at1 g.out.pr z) (at1 b.out.pr z))
    (clean : Clean (at1 p.out.pr z)) :
    let v := at1 p.out.pr z
    let X := at1 a.out.pr z
    let Y := at1 b.out.pr z
    let C := at1 g.out.pr z
    Signed (eqAt Z (numeral (lscope v) X) (numeral (lscope v) Y))
      (eqAt Z (numeral (rscope v) X) (numeral (rscope v) Y)) C →
    treeCheckM (at1 (p.Matrix_arithmetic a b g).out.pr z) C = O := by
  intro v X Y C own
  let x := numeral (lscope v) X
  let y := numeral (lscope v) Y
  let D := unpack x y C
  obtain ⟨P,hp,r⟩ := terms C
  obtain ⟨i,j',hi,hj,e⟩ := arithmetic_val _ _ _ _ _ _ h j clean hp r
  rw [e]
  apply wrap_ok _ _ _ _ own.1
  have keep := unpack_keeps x y C
  have line : Connect D x y (lnHypM x y) := lineCheck_hyp (memM_cons_tail (Closing.inside ..))
  have total := ((LowDigits.connection p z h).sym.weaken keep).trans
    (line.trans ((LowDigits.connection p z j).weaken keep))
  apply pair_checked hp r hi.1 hj.1 keep
  · rw [hi.2,hj.2]
    apply keep.mem
    have neg := own.2
    rw [eqAt,eq_nat] at neg
    exact neg
  · exact total.1
  rw [hi.2,hj.2]
  exact total.2

#print axioms arithmetic_ok
end StockSponsor.PRA.Delayed.Covariance

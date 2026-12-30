import StockSponsorPRADelayedMatrixRoster
/-!
**Search terms** · EqSubst | Rep.seek | first matching key | guard and slot selection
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

def pickRow (A : Type) [Pack A] :=
  let a := Rep.ofInput (id : (Bool × A) × Option A → (Bool × A) × Option A)
  Static.binary (a.first.first.ifBit a.first.second.some a.second).out.pr

open Aperture.Code (pair one eqIf inc second)

def flagRow : PR 2 :=
  let p := PR.proj 0
  let k := PR.proj 1
  let key := pair (one Aperture.Code.first p) (one Aperture.Code.first (one second p))
  pair (eqIf key k (inc .zero) .zero) p

def key (p : M) := pairN (F p) (F (G p))

def seek (k xs : M) := foldrM (pickRow Nat) (at2 (mapVec flagRow) xs k) Z

theorem flag_val (p k : M) :
    at2 flagRow p k = pairN (if key p = k then O else Z) p := by
  unfold at2 flagRow
  simp only [pairE,StockLegacyInitGate.equalEval,oneE,fE,gE,Equations.proj,incE,Equations.zero]
  rfl

theorem pick_val (b p r : M) :
    at2 (pickRow Nat) (pairN b p) r = if b = Z then r else S p := by
  simp only [pickRow,binary_M,Rep.ifBit,Calc_change_M,Rep.some]
  erw [Calc_pick_M]
  simp only [Calc_succ_M,Rep_first_M,Rep_second_M,Rep_ofInput_M,fstPair,sndPair,Calc_K_M,lit_zero]

theorem seek_zero (k : M) : seek k Z = Z := by
  rw [seek,mapVec_Z,foldrM_Z]

theorem seek_cons (k p xs : M) :
    seek k (consN p xs) = if key p = k then S p else seek k xs := by
  rw [seek,mapVec_cons,flag_val,foldrM_cons,pick_val]
  split
  · rw [ite_eq_right oneNeZero]
  rw [ite_eq_left rfl]
  rfl

theorem seek_eq [Pack A] {xs : X → List A} (flag : X → A → Bool) (p : Rep u xs)
    (q : Rep (fun z : A × X => Aperture.Batch.encode (code z.1) (u z.2))
      (fun z => flag z.2 z.1)) (z k : M)
    (test : ∀ a, at1 q.out.pr (pairN a z) = if key a = k then O else Z) :
    at1 (Rep.seek flag p q).out.pr z = seek k (at1 p.out.pr z) := by
  rw [Rep.seek,Rep_change_M,Rep_foldRight_M,tabulate_eval,Rep.none,Calc_K_M,lit_zero]
  unfold seek
  refine congrArg (fun x => foldrM (pickRow Nat) x Z) ?_
  apply StockD4GuardWidth.map_congr
  intro a
  rw [binary_M,Rep_pair_M,item_rep,test,flag_val]

theorem test_key {s t : X → SortTy} {j : X → Nat} (p : Rep u s) (q : Rep u t)
    (i : Rep u n) (r : Rep u j) (z : M) :
    at1 (p.testKey q i r).out.pr z =
      if pairN (at1 p.out.pr z) (at1 i.out.pr z) = pairN (at1 q.out.pr z) (at1 r.out.pr z)
      then O else Z := by
  unfold Rep.testKey Rep.ifSort Rep.ifNat Rep.pick
  rw [Rep_change_M,Calc_change_M,Calc_pick_M,Calc_change_M,Calc_pick_M]
  simp only [Rep.Bool_true,Rep.Bool_false,Calc_K_M,lit_zero,lit_one]
  by_cases h : at1 p.out.pr z = at1 q.out.pr z
  · rw [ite_eq_left h,h]
    by_cases e : at1 i.out.pr z = at1 r.out.pr z
    · rw [e,ite_eq_left rfl,ite_eq_left rfl]
    rw [ite_eq_right e,ite_eq_right (fun k => e (by simpa only [sndPair] using congrArg G k))]
  rw [ite_eq_right h,ite_eq_right (fun k => h (by simpa only [fstPair] using congrArg F k))]

#print axioms seek_eq
#print axioms test_key
end StockSponsor.PRA.Delayed.Covariance

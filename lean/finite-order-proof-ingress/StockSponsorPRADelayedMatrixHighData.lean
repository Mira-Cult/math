import StockSponsorPRADelayedMatrixPrev
/-!
**Search terms** · EqSubst | Rep.seek | first matching key | set slot initialization | flatMap | ordered keys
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


theorem high_data (p : Rep u l) (q : Rep u c) (g : Rep u t)
    (x : Rep u m) (y : Rep u n') (z j : M) (hs : at1 g.out.pr z = S j) :
    let v := at1 (high p q g x y).out.pr z
    nums v = at1 (p.Provider_values q).out.pr z ∧
    slots v = consN (pairN (S j) (pairN Z (node2M 0 (at1 x.out.pr z) (at1 y.out.pr z))))
      (at1 (prevSlots p q g.Static_below).out.pr z) := by
  intro v
  unfold v high Rep.Matrix_beginSet
  simp only [id,Rep.View_mk,nums,slots]
  erw [Rep_pair_M,sndPair,Rep_pair_M,sndPair,Rep_pair_M,sndPair,Rep_pair_M,sndPair,
    Rep_pair_M,fstPair,sndPair]
  refine ⟨rfl,?_⟩
  let slot := g.Static_below.sortSet.Slot_mk (Rep.K 0) (x.D_read y)
  change at1 (slot.cons (prevSlots p q g.Static_below)).out.pr z = _
  simp only [Rep_cons_M,slot,Rep.Slot_mk,Rep_pair_M,Rep_K_M,lit_zero,Rep.D_read,args2_M,
    SetRefl.below_val _ _ _ hs]

theorem values_at (p : Rep u l) (q : Rep u c) (z i : M)
    (fit : Visible (at1 q.out.pr z) Z i) :
    i <ₚ size (at1 (p.Provider_values q).out.pr z) ∧
    valAtM i (at1 (p.Provider_values q).out.pr z) = readName (at1 p.out.pr z) Z i := by
  have len : at1 (q.Ctx_depth Rep.sortNat).List_range.out.pr z =
      indices (valAtM Z (at1 q.out.pr z)) := by
    rw [range_rep,Roster.depth_eval,Rep.sortNat,Calc_K_M,lit_zero]
  unfold Rep.Provider_values
  rw [tab_size,tab_at,len,indices_size,indices_at _ _ fit.2]
  · refine ⟨fit.2,?_⟩
    rw [Rep.namesNat,read_eval,param_rep,Rep.sortNat,Calc_K_M,lit_zero,item_rep]
  rw [len,indices_size]; exact fit.2

theorem low_mode (p : Rep u l) (q : Rep u c) (g : Rep u r) (x : Rep u m)
    (y : Rep u n') (z : M) : F (at1 (low p q g x y).out.pr z) = Z := by
  unfold low Rep.Matrix_change
  simp only [id,Rep.View_mk]
  erw [Rep_pair_M,fstPair]
  rw [Rep.Bool_false,Calc_K_M,lit_zero]

theorem prior_set (p : Rep u l) (q : Rep u c) (h : Rep u t) (z j s i x y C : M)
    (hs : at1 h.sortSet.out.pr z = S j) (nz : s ≠ Z)
    (fit : Visible (at1 q.out.pr z) s i)
    (ok : HasGuards (at1 p.out.pr z) (at1 q.out.pr z) C) :
    let b := consN (pairN (S j) (pairN Z (node2M 0 x y))) (at1 (prevSlots p q h).out.pr z)
    let n := if S j = s then S i else i
    let a := readName (at1 p.out.pr z) s i
    found b s n ≠ Z ∧ Directed C s a a (desc b s n) := by
  intro b n a
  have r := prev_hit p q h z (S j) s i hs nz fit
  have e : found b s n = S (at2 shiftPR (olderSlot (at1 p.out.pr z) s i) (S j)) := by
    unfold b
    rw [found,seek_cons,ite_eq_right]
    · exact r
    rw [key_matches,fstPair,sndPair,fstPair]
    rintro ⟨eq,k⟩
    unfold n at k
    rw [ite_eq_left eq] at k
    exact Equations.nz _ k.symm
  have m := ok _ _ fit
  rw [Numeric.guard,condNZ nz] at m
  rw [desc,e,predS,shift_slot]
  refine ⟨Equations.nz _,?_⟩
  split
  · rw [sndPair,sndPair,olderSlot,sndPair,sndPair]; exact direct m
  rw [olderSlot,sndPair,sndPair]; exact direct m

#print axioms high_data
#print axioms prior_set
#print axioms values_at
end StockSponsor.PRA.Delayed.Covariance

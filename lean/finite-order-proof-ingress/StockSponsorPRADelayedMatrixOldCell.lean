import StockSponsorPRADelayedMatrixSeekHit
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

open Linked (Keeps)
variable {gs : X → List GuardCell}

theorem old_cell (p : Rep u gs) (j : Rep u n) (x w : M)
    (hit : seek (pairN Z (at1 j.out.pr x)) (at1 p.out.pr x) = S w) :
    at1 (p.Matrix_oldCell j).out.pr x = self (F (G (G w))) (G (G (G w))) := by
  let a := Rep.item (A:=GuardCell) u
  let f := a.GuardCell_sort.testKey Rep.sortNat a.GuardCell_index (j.param GuardCell)
  let g := Rep.seek (fun x (a : GuardCell) => decide (a.sort = SortTy.nat ∧ a.index = n x)) p f
  let q := g.getD (Rep.sortNat.GuardCell_mk j Rep.E_zero (Rep.K 0))
  have read : at1 g.out.pr x = S w := by
    unfold g
    rw [seek_eq _ _ _ x (pairN Z (at1 j.out.pr x)) _ ,hit]
    intro i
    simp only [f,test_key,Rep.GuardCell_sort,Rep.GuardCell_index,Rep.fieldsGuardCell,
      Rep_first_M,Rep_second_M,a,item_rep,param_rep,Rep.sortNat,Calc_K_M,lit_zero,key]
    split <;> simp_all only [ite_true,ite_false]
  have val : at1 q.out.pr x = w := getD_val _ _ _ _ read
  change at1 (q.GuardCell_tag.StockNatMatrixCov_selfCell q.GuardCell_fromTail).out.pr x = _
  rw [self_eval]
  simp only [Rep.GuardCell_tag,Rep.GuardCell_fromTail,Rep.fieldsGuardCell,
    Rep_first_M,Rep_second_M,val]

theorem guard_key (p : Rep u l) (q : Rep u c) (a : Rep u r) (x j : M)
    (lt : j <ₚ size (at1 q.Scope_keys.out.pr x)) :
    key (valAtM j (at1 (p.Matrix_guardRows q a).out.pr x)) =
      valAtM j (at1 q.Scope_keys.out.pr x) := by
  rw [guard_at _ _ _ _ _ lt,key,fstPair,sndPair,fstPair,StockPairRaw.pair_eta]

theorem old_hit (p : Rep u l) (q : Rep u c) (a : Rep u r) (x i : M)
    (fit : Roster.Visible (at1 q.out.pr x) Z i) :
    ∃ j, seek (pairN Z i) (at1 (p.Matrix_guardRows q a).out.pr x) =
      S (pairN Z (pairN i (pairN (readName (at1 p.out.pr x) Z i) (size (at1 a.out.pr x) ⊖ₚ j)))) := by
  obtain ⟨h,e⟩ := firstSlot_hit ((Roster.member_keys q x Z i).mpr fit)
  have hit := (guard_key p q a x _ h).trans e
  obtain ⟨j,lt,keyj,res⟩ := seek_index _ _ _ (by rw [guard_size]; exact h) hit
  rw [guard_size] at lt
  rw [guard_key _ _ _ _ _ lt] at keyj
  rw [guard_at _ _ _ _ _ lt,keyj,fstPair,sndPair] at res
  exact ⟨j,res⟩

theorem roster_size (p : Rep u l) (q : Rep u c) (a : Rep u r) (x : M) :
    size (at1 (p.Matrix_rosterCells q a).out.pr x) = valAtM Z (at1 q.out.pr x) := by
  rw [Rep.Matrix_rosterCells,tab_size,range_rep,indices_size,Roster.depth_eval,
    Rep.sortNat,Calc_K_M,lit_zero]

theorem roster_at (p : Rep u l) (q : Rep u c) (a : Rep u r) (x i : M)
    (fit : Roster.Visible (at1 q.out.pr x) Z i) :
    ∃ k, valAtM i (at1 (p.Matrix_rosterCells q a).out.pr x) =
      self (readName (at1 p.out.pr x) Z i) k := by
  obtain ⟨j,e⟩ := old_hit p q a x i fit
  have len : at1 (q.Ctx_depth Rep.sortNat).List_range.out.pr x =
      indices (valAtM Z (at1 q.out.pr x)) := by
    rw [range_rep,Roster.depth_eval,Rep.sortNat,Calc_K_M,lit_zero]
  refine ⟨size (at1 a.out.pr x) ⊖ₚ j,?_⟩
  rw [Rep.Matrix_rosterCells,tab_at,len,indices_at _ _ fit.2]
  · rw [old_cell _ _ _ (pairN Z (pairN i (pairN (readName (at1 p.out.pr x) Z i)
        (size (at1 a.out.pr x) ⊖ₚ j)))),sndPair,sndPair,fstPair,sndPair]
    rw [item_rep,param_rep]; exact e
  rw [len,indices_size]; exact fit.2

#print axioms old_cell
#print axioms old_hit
#print axioms roster_at
end StockSponsor.PRA.Delayed.Covariance

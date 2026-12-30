import StockSponsorPRADelayedMatrixLowQF
/-!
**Search terms** · EqSubst | indexed roster | ordered context keys | guard row lookup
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

section
variable [Pack A] [Pack B] {xs : X → List A} {a : X → A}

theorem tab_size (f : X → A → B) (p : Rep u xs)
    (g : Rep (fun z : A × X => Aperture.Batch.encode (code z.1) (u z.2)) (fun z => f z.2 z.1))
    (x : M) : size (at1 (Rep.tabulate f p g).out.pr x) = size (at1 p.out.pr x) := by
  rw [tabulate_eval]
  exact mapAt_length ..

theorem tab_at (f : X → A → B) (p : Rep u xs)
    (g : Rep (fun z : A × X => Aperture.Batch.encode (code z.1) (u z.2)) (fun z => f z.2 z.1))
    (x i : M) (lt : i <ₚ size (at1 p.out.pr x)) :
    valAtM i (at1 (Rep.tabulate f p g).out.pr x) =
      at1 g.out.pr (pairN (valAtM i (at1 p.out.pr x)) x) := by
  rw [tabulate_eval]
  exact (mapAt_lookup _ _ lt).trans (binary_M ..)

theorem list_at (p : Rep u xs) (i : Rep u n) (q : Rep u a) (x : M)
    (lt : at1 i.out.pr x <ₚ size (at1 p.out.pr x)) :
    at1 (p.List_getD i q).out.pr x = valAtM (at1 i.out.pr x) (at1 p.out.pr x) := by
  rw [Rep.List_getD,Rep_change_M]
  apply getD_val
  rw [Rep.get?,Calc_combine_M]
  exact Linked.lookup_hit lt

theorem length_at (p : Rep u xs) (x : M) :
    at1 p.length.out.pr x = size (at1 p.out.pr x) := by
  unfold Rep.length Static.fromCalc
  rw [Calc_change_M,Calc_len_M]; rfl

theorem indexed_size (p : Rep u xs) (d : A) (x : M) :
    size (at1 (p.indexed d).out.pr x) = size (at1 p.out.pr x) := by
  rw [Rep.indexed,Rep_change_M,tab_size,range_rep,indices_size,length_at]

theorem indexed_at (p : Rep u xs) (d : A) (x i : M) (lt : i <ₚ size (at1 p.out.pr x)) :
    valAtM i (at1 (p.indexed d).out.pr x) = pairN (valAtM i (at1 p.out.pr x)) i := by
  rw [Rep.indexed,Rep_change_M,tab_at,range_rep,length_at,indices_at _ _ lt,
    Rep_pair_M,list_at,param_rep,item_rep]
  · rw [item_rep,param_rep]; exact lt
  rw [range_rep,length_at,indices_size]; exact lt
end

theorem ordered_size (p : Rep u c) (x : M) :
    size (at1 p.Matrix_ordered.out.pr x) = size (at1 p.Scope_keys.out.pr x) := by
  rw [Rep.Matrix_ordered,tab_size,indexed_size]

theorem ordered_at (p : Rep u c) (x i : M) (lt : i <ₚ size (at1 p.Scope_keys.out.pr x)) :
    let k := valAtM i (at1 p.Scope_keys.out.pr x)
    valAtM i (at1 p.Matrix_ordered.out.pr x) = pairN (F k) (pairN (G k) i) := by
  intro k
  rw [Rep.Matrix_ordered,tab_at,indexed_at _ _ _ _ lt]
  · simp only [Rep_pair_M,Rep_first_M,Rep_second_M,item_rep,fstPair,sndPair,k]
  rw [indexed_size]; exact lt

theorem guard_size (p : Rep u l) (q : Rep u c) (a : Rep u r) (x : M) :
    size (at1 (p.Matrix_guardRows q a).out.pr x) = size (at1 q.Scope_keys.out.pr x) := by
  rw [Rep.Matrix_guardRows,tab_size,ordered_size]

theorem guard_at (p : Rep u l) (q : Rep u c) (a : Rep u r) (x i : M)
    (lt : i <ₚ size (at1 q.Scope_keys.out.pr x)) :
    let k := valAtM i (at1 q.Scope_keys.out.pr x)
    valAtM i (at1 (p.Matrix_guardRows q a).out.pr x) =
      pairN (F k) (pairN (G k) (pairN (readName (at1 p.out.pr x) (F k) (G k))
        (size (at1 a.out.pr x) ⊖ₚ i))) := by
  intro k
  rw [Rep.Matrix_guardRows,tab_at,ordered_at _ _ _ lt]
  · simp only [Rep.GuardCell_mk,Rep_pair_M,read_eval,diff_rep,param_rep,length_at,
      Rep_first_M,Rep_second_M,item_rep,fstPair,sndPair,k]
  rw [ordered_size]; exact lt

#print axioms indexed_at
#print axioms ordered_at
#print axioms guard_at
end StockSponsor.PRA.Delayed.Covariance

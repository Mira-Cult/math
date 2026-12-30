import StockSponsorPRADelayedMatrixSeek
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

open StockPairRaw (cons_eta)

theorem seek_hits (k : M) : ∀ xs : M, ∀ i, i <ₚ size xs → key (valAtM i xs) = k →
    seek k xs ≠ Z := by
  apply strongQF
  · apply boundedQF (p:=fun xs i => key (valAtM i xs) = k → seek k xs ≠ Z) (b:=size)
    · unfold size; pra_matrix
    unfold key valAtM run seek foldrM pairN tri F G
    pra_matrix
  intro xs ih i hi hit
  by_cases z : xs = Z
  · rw [z,size_zero] at hi; exact False.elim (noSuccZ _ hi)
  obtain ⟨p,r,rfl⟩ := (show ∃ p r, xs = consN p r from ⟨_,_,(cons_eta xs z).symm⟩)
  rw [seek_cons]
  split
  · exact Equations.nz _
  rename_i miss
  by_cases e : i = Z
  · rw [e,valAtM_cons_Z] at hit; exact False.elim (miss hit)
  rw [← pos e,valAtM_cons_S] at hit
  rw [← pos e,size_cons] at hi
  exact ih _ (consGrows ..) _ (lePred hi) hit

theorem seek_sound (k : M) : ∀ xs : M, seek k xs ≠ Z →
    key (Aperture.PRA.P (seek k xs)) = k ∧ memM (Aperture.PRA.P (seek k xs)) xs = O := by
  apply strongQF
  · unfold key memM seek foldrM pairN tri F G
    pra_matrix
  intro xs ih live
  by_cases z : xs = Z
  · rw [z,seek_zero] at live; exact False.elim (live rfl)
  obtain ⟨p,r,rfl⟩ := (show ∃ p r, xs = consN p r from ⟨_,_,(cons_eta xs z).symm⟩)
  rw [seek_cons] at live ⊢
  by_cases e : key p = k
  · rw [ite_eq_left e,predS]
    exact ⟨e,Closing.inside ..⟩
  rw [ite_eq_right e] at live ⊢
  obtain ⟨a,b⟩ := ih _ (consGrows ..) live
  exact ⟨a,memM_cons_tail b⟩

theorem seek_index (k xs i : M) (hi : i <ₚ size xs) (hit : key (valAtM i xs) = k) :
    ∃ j, j <ₚ size xs ∧ key (valAtM j xs) = k ∧ seek k xs = S (valAtM j xs) := by
  have nz := seek_hits k xs i hi hit
  obtain ⟨e,m⟩ := seek_sound k xs nz
  obtain ⟨lt,eq⟩ := firstSlot_hit m
  exact ⟨_,lt,by rwa [eq],by rw [eq,pos nz]⟩

#print axioms seek_index
end StockSponsor.PRA.Delayed.Covariance

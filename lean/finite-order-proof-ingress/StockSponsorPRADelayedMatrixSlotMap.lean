import StockSponsorPRADelayedMatrixRows
/-!
**Search terms** · EqSubst | Rep.seek | first matching key | slot reindexing | map fusion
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


theorem seek_map (f : PR 2) (z k t : M)
    (test : ∀ a, key (at2 f a z) = t ↔ key a = k) :
    ∀ xs : M, seek k xs ≠ Z →
    seek t (at2 (mapVec f) xs z) = S (at2 f (Aperture.PRA.P (seek k xs)) z) := by
  apply strongQF
  · unfold seek foldrM; pra_matrix
  intro xs ih live
  by_cases e : xs = Z
  · rw [e,seek_zero] at live; exact False.elim (live rfl)
  obtain ⟨p,r,rfl⟩ := (show ∃ p r, xs = consN p r from ⟨_,_,(cons_eta xs e).symm⟩)
  rw [seek_cons] at live ⊢
  rw [mapVec_cons,seek_cons]
  by_cases b : key p = k
  · rw [ite_eq_left b,ite_eq_left ((test p).mpr b),predS]
  rw [ite_eq_right b] at live ⊢
  rw [ite_eq_right (mt (test p).mp b)]
  exact ih _ (consGrows ..) live

theorem swap_slot (p z : M) :
    at2 (Static.binary swaps) p z = pairN (F p) (pairN (F (G p)) (node1M 5 (G (G p)))) := by
  rw [binary_M,swaps]
  let a := Rep.item (A:=Static.Matrix.Slot) (fun _ : Unit => 0)
  change at1 (a.Slot_sort.pair (a.Slot_idx.pair a.Slot_d.D_flip)).out.pr (pairN p z) = _
  simp only [Rep_pair_M,Rep.D_flip,args1_M,Rep.Slot_sort,Rep.Slot_idx,Rep.Slot_d,
    Rep.fieldsSlot,Rep_first_M,Rep_second_M,a,item_rep]

theorem shift_slot (p s : M) :
    at2 shiftPR p s = if F p = s then pairN (F p) (pairN (S (F (G p))) (G (G p))) else p := by
  rw [shiftPR,binary_M,shift_eval,item_rep,param_rep,Rep_ofInput_M]

theorem key_matches (p s i : M) : key p = pairN s i ↔ F p = s ∧ F (G p) = i := by
  constructor
  · intro e
    exact ⟨by simpa only [key,fstPair] using congrArg F e,
      by simpa only [key,sndPair] using congrArg G e⟩
  rintro ⟨rfl,rfl⟩
  rfl

theorem shifted_key (p t i s : M) :
    key (at2 shiftPR p s) = pairN t (if s = t then S i else i) ↔ key p = pairN t i := by
  rw [shift_slot,key_matches,key_matches]
  by_cases e : F p = s
  · rw [ite_eq_left e,fstPair,sndPair,fstPair,e]
    by_cases h : s = t
    · rw [ite_eq_left h]
      exact and_congr_right (fun _ => ⟨fun b => by simpa only [predS] using congrArg Aperture.PRA.P b,
        congrArg S⟩)
    simp only [h,false_and]
  rw [ite_eq_right e]
  exact and_congr_right (fun h => by rw [ite_eq_right (fun b => e (h.trans b.symm))])

#print axioms seek_map
#print axioms swap_slot
#print axioms shifted_key
end StockSponsor.PRA.Delayed.Covariance

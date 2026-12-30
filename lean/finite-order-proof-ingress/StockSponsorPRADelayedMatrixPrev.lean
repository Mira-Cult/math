import StockSponsorPRADelayedMatrixHighQF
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


open StockPairRaw (cons_eta)
open StockRawAppend (app_zero app_cons)

def olderSlot (l s i : M) :=
  let x := readName l s i
  pairN s (pairN i (node2M 0 x x))

theorem seek_flat (f : PR 2) (z l s t i : M) (nz : t ≠ Z)
    (eq : ∀ p, at2 f p z = if F p = Z then Z else
      consN (at2 shiftPR (olderSlot l (F p) (F (G p))) s) Z) :
    ∀ xs : M, found xs t i ≠ Z →
      found (foldrM mergeList (at2 (mapVec f) xs z) Z) t (if s = t then S i else i) =
      S (at2 shiftPR (olderSlot l t i) s) := by
  let j := if s = t then S i else i
  change ∀ xs : M, found xs t i ≠ Z →
      found (foldrM mergeList (at2 (mapVec f) xs z) Z) t j =
      S (at2 shiftPR (olderSlot l t i) s)
  generalize hv : S (at2 shiftPR (olderSlot l t i) s) = v
  apply strongQF
  · unfold found seek foldrM; pra_matrix
  intro xs ih hit
  by_cases e : xs = Z
  · rw [e,found,seek_zero] at hit; exact False.elim (hit rfl)
  obtain ⟨p,r,rfl⟩ := (show ∃ p r, xs = consN p r from ⟨_,_,(cons_eta xs e).symm⟩)
  rw [found,seek_cons] at hit
  rw [mapVec_cons,foldrM_cons,merge_eval,eq]
  by_cases b : key p = pairN t i
  · obtain ⟨h,k⟩ := (key_matches ..).mp b
    rw [h,k,ite_eq_right nz,app_cons,found,seek_cons,ite_eq_left,← hv]
    exact (shifted_key ..).mpr (by rw [olderSlot,key,fstPair,sndPair,fstPair])
  rw [ite_eq_right b] at hit
  have use := ih _ (consGrows ..) hit
  split
  · rw [app_zero]; exact use
  rw [app_cons,app_zero,found,seek_cons,ite_eq_right]
  · exact use
  intro h
  apply b
  simpa only [olderSlot,key,fstPair,sndPair] using (shifted_key ..).mp h

open Static.Matrix (Key Slot)

theorem more_val {k : X → Key} (p : Rep u l) (q : Rep u t) (a : Rep u k) (z : M) :
    let b := at1 a.out.pr z
    at1 (p.Matrix_more q a).out.pr z = if F b = Z then Z else
      consN (at2 shiftPR (olderSlot (at1 p.out.pr z) (F b) (F (G b)))
        (at1 q.sortSet.out.pr z)) Z := by
  let x := p.Scope_names a.first a.second.first
  let r := a.first.Slot_mk a.second.first (x.D_read x)
  change at1 (a.first.ifSort Rep.sortNat (Rep.nil (A:=Slot))
    ((r.Slot_shift q.sortSet).cons Rep.nil)).out.pr z = _
  rw [sort_if,Rep_cons_M,Rep_nil_M,shift_eval,shift_slot]
  simp only [r,x,Rep.Slot_mk,Rep_pair_M,Rep.D_read,args2_M,read_eval,Rep_first_M,
    Rep_second_M,olderSlot]
  rfl

def prevSlots (p : Rep u l) (q : Rep u c) (h : Rep u t) :=
  Rep.flatMap (fun x => Static.Matrix.more (l x) (t x)) q.Matrix_ordered
    ((p.param Key).Matrix_more (h.param Key) (Rep.item u))

theorem prev_hit (p : Rep u l) (q : Rep u c) (h : Rep u t) (z s j i : M)
    (hs : at1 h.sortSet.out.pr z = s) (nz : j ≠ Z)
    (fit : Visible (at1 q.out.pr z) j i) :
    found (at1 (prevSlots p q h).out.pr z) j (if s = j then S i else i) =
      S (at2 shiftPR (olderSlot (at1 p.out.pr z) j i) s) := by
  obtain ⟨lt,e⟩ := firstSlot_hit ((Roster.member_keys q z j i).mpr fit)
  unfold prevSlots Rep.flatMap Rep.flat
  rw [Rep_change_M,Rep_change_M,Rep_foldRight_M,tabulate_eval,Rep_nil_M]
  apply seek_flat _ _ _ _ _ _ nz
  · intro a
    rw [binary_M,more_val,item_rep,param_rep]
    rw [← hs,Rep.sortSet,Calc_succ_M,param_rep,Rep.sortSet,Calc_succ_M]
  apply seek_hits _ _ _ (by rw [ordered_size]; exact lt)
  rw [ordered_at _ _ _ lt,e,key,fstPair,sndPair,fstPair,fstPair,sndPair]

#print axioms seek_flat
#print axioms prev_hit
end StockSponsor.PRA.Delayed.Covariance

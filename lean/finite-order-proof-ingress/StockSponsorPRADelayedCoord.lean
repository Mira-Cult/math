import StockSponsorPRADelayedConnectives
import StockSponsorPRAAnchoredLineMembership

/-!
**Search terms** · guard keys | scoped coordinate lookup | first slot | key-preserving remap
-/
set_option autoImplicit false
set_option warningAsError true

namespace StockSponsor.PRA.Delayed
open Aperture.Bridge (PR)
open Aperture.Code (one two inc pair)
open Aperture.PRA
open Aperture.PRA.StockWordFields (push_model tail_model)
open Aperture.PRA.StockPairRaw (cons_eta)
open StockD4CodeHeader (frame instr plan mk okPR and_eval eq_eval)
open StockD4CodeBasic (header sel f p)
open StockD4CodeSigned (vals fields sel_eval)
open StockD4CodeMux (mux chosen select)
open StockIndexedUnifiedPRArithmetic (field matchTag)
open StockIndexedUnifiedPRRawRoles (lenPR)
open StockIndexedUnifiedPRPaint (pushPR)
open StockIndexedUnifiedPRScaffold (tailPR)
open StockIndexedUnifiedPRRawPaint (paintPR)
open StockIndexedUnifiedPRRawRoles (big)
attribute [local instance] Classical.propDecidable
variable {M : Type} [Ops M] [Model M]


open StockD4CodeHeader (instr_mk frame_mk plan_mk)
open StockD4CompanionInvariant (wanted previous)
open StockD4LeafInfer (tagWord firstArg)
open StockSponsor.Static.Occurrence (target inferAt)

open StockSponsor.Static (Rep binary Pack)
open StockLogicalInput23 (GuardKey)
open StockIndexedUnifiedPRRawPaintRows (mapVec)
open StockModelOrderedCat (size len_map)

-- Port.coord pairs the search key first, opposite to Static.firstSlot.
theorem coordinate {X : Type} {u : X → Nat} {q : X → GuardKey} {l : X → List GuardKey}
    (p : Rep u q) (r : Rep u l) (x : M) :
    at1 (p.Port_coord r).out.pr x = firstSlotM (at1 p.out.pr x) (at1 r.out.pr x) := by
  erw [Rep.Port_coord,Rep_change_M,Rep_foldRight_M,tabulate_eval,Rep_K_M,lit_zero]
  let w := Rep.ofInput (id : (GuardKey × GuardKey) × Nat → (GuardKey × GuardKey) × Nat)
  let h := w.first.first.pick Static.Port.key_inj w.first.second (Rep.K 0) (w.second.sum (Rep.K 1))
  let f := binary h.out.pr
  let g := binary ((p.param GuardKey).pair (Rep.item u)).out.pr
  have step (a b j : M) : at2 f (pairN a b) j = if a = b then Z else S j := by
    rw [binary_M]
    unfold h w Rep.pick Rep.sum Static.fromCalc Rep.nat
    rw [Calc_change_M,Calc_pick_M,Rep_first_M,Rep_first_M,Rep_second_M,Rep_first_M,
      Rep_ofInput_M,Rep_K_M,lit_zero,Calc_plus_M,Rep_second_M,Rep_ofInput_M,
      Rep_K_M,lit_one,fstPair,fstPair,sndPair,sndPair,O,addS,addZ]
  have m (a : M) : at2 g a x = pairN (at1 p.out.pr x) a := by
    rw [binary_M,Rep_pair_M]
    unfold Rep.item Rep.param
    rw [Rep_via_M,Calc_fst_M,Calc_snd_M,Calc_input_M,fstPair,sndPair]
  let a := two (foldrPR f) (mapVec g) .zero
  let b : PR 2 := two firstSlotPR (one p.out.pr (.proj 1)) (.proj 0)
  have eq (xs : M) : at2 a xs x = foldrM f (at2 (mapVec g) xs x) Z ∧
      at2 b xs x = firstSlotM (at1 p.out.pr x) xs := by
    constructor
    · unfold at2 a; rw [twoE,Equations.zero]; rfl
    · unfold at2 b; rw [twoE,oneE,Equations.proj,Equations.proj]; rfl
  rw [← (eq _).1,← (eq _).2]
  apply list_induction_eq
  · rw [(eq _).1,(eq _).2,StockModelPackedMap.nil,foldrM_Z,firstSlotM_Z]
  · intro y xs ih
    rw [(eq _).1,(eq _).2] at ih ⊢
    rw [StockModelPackedMap.cons,foldrM_cons,m,step,firstSlotM_cons,ih,eq_comm (a:=y)]

theorem guard_recover (g : PR 2) (w keys i : M) (hi : i <ₚ size keys) :
    let H := at2 (mapVec g) keys w
    let j := firstSlotM (valAtM i keys) keys
    j <ₚ size H ∧ valAtM j H = valAtM i H := by
  intro H j
  obtain ⟨fit,e⟩ := firstSlot_hit (Anchored.original_membership hi)
  unfold H j
  rw [len_map]
  refine ⟨fit,?_⟩
  exact (Anchored.mapAt_lookup g w fit).trans
    ((congrArg (fun z => at2 g z w) e).trans (Anchored.mapAt_lookup g w hi).symm)

#print axioms coordinate
#print axioms guard_recover
end StockSponsor.PRA.Delayed

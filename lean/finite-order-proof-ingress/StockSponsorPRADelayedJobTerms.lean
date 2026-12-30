import StockSponsorPRADelayedCoverage

/-!
**Search terms** · arithmetic job requests | PR terms | actual recursive calls
-/
set_option autoImplicit false
set_option warningAsError true
namespace StockSponsor.PRA.Delayed.Linked
open Aperture.Bridge (PR)
open Aperture.Code (one two pair)
open Aperture.PRA
open StockIndexedUnifiedPRTableAt (appendAt tableAt)
attribute [local instance] Classical.propDecidable
variable {M : Type} [Ops M] [Model M]
set_option maxHeartbeats 1800000
set_option maxRecDepth 6000


open Static (Rep)
open Static.Numerals (Gauge)
open RichGentzen (Br E Line)
variable {a b c d e : M → M}

theorem pairTerm (ha : Term a) (hb : Term b) : Term (fun x => pairN (a x) (b x)) := by
  obtain ⟨p,u,h⟩ := packTerm ha
  obtain ⟨q,v,k⟩ := packTerm hb
  rw [show a = fun y => at2 p y u from funext fun y => (h y).symm,
      show b = fun y => at2 q y v from funext fun y => (k y).symm]
  unfold pairN tri
  pra_matrix

omit [Model M] in
theorem atTerm (f : PR 1) (ha : Term a) : Term (fun x => at1 f (a x)) :=
  termAt (a:=fun y => at1 f y) (by pra_matrix) ha

omit [Model M] in
theorem resultTerm (ha : Term a) : Term (fun x => result (a x)) := by
  refine termAt (a:=result) ?_ ha
  unfold result closeVal launchM stateM pushM G consN pairN tri run
  pra_matrix

theorem completeTerm (ha : Term a) (hb : Term b) :
    Term (fun x => complete (a x) (b x)) := by
  have k : Term (fun y : M => complete (F y) (G y)) := by
    unfold complete foldrM F G
    pra_matrix
  simpa only [fstPair,sndPair] using termAt k (pairTerm ha hb)

theorem moveTerm (ha : Term a) (hb : Term b) (hc : Term c) (hd : Term d) (he : Term e) :
    Term (fun x => move (a x) (b x) (c x) (d x) (e x)) := by
  let z := Rep.ofInput (id : Gauge × E × E × Line × Br → _)
  let m := z.first.Numerals_move z.second.first z.second.second.first
    z.second.second.second.first z.second.second.second.second
  have h := atTerm m.out.pr (pairTerm ha (pairTerm hb (pairTerm hc (pairTerm hd he))))
  unfold m z at h
  simp only [move_eval,Rep_first_M,Rep_second_M,Rep_ofInput_M,fstPair,sndPair] at h
  exact h

theorem oldAtTerm (ha : Term a) (hb : Term b) (hc : Term c) :
    Term (fun x => oldAt (a x) (b x) (c x)) := by
  let z := Rep.ofInput (id : Gauge × E × Br → _)
  let m := z.first.Numerals_oldAt z.second.first z.second.second
  have h := atTerm m.out.pr (pairTerm ha (pairTerm hb hc))
  unfold m z at h
  simp only [oldAt_eval,Rep_first_M,Rep_second_M,Rep_ofInput_M,fstPair,sndPair] at h
  exact h

theorem indAtTerm (ha : Term a) (hb : Term b) :
    Term (fun x => indAt (a x) (b x)) := by
  let z := Rep.ofInput (id : Gauge × Br → _)
  let m := z.first.Numerals_indAt z.second
  have h := atTerm m.out.pr (pairTerm ha hb)
  unfold m z at h
  simp only [indAt_eval,Rep_first_M,Rep_second_M,Rep_ofInput_M,fstPair,sndPair] at h
  exact h

theorem startAtTerm (ha : Term a) (hb : Term b) :
    Term (fun x => startAt (a x) (b x)) := by
  let z := Rep.ofInput (id : Gauge × Br → _)
  let m := z.first.Numerals_startAt z.second
  have h := atTerm m.out.pr (pairTerm ha hb)
  unfold m z at h
  simp only [startAt_eval,Rep_first_M,Rep_second_M,Rep_ofInput_M,fstPair,sndPair] at h
  exact h

theorem stepAtTerm (ha : Term a) (hb : Term b) :
    Term (fun x => stepAt (a x) (b x)) := by
  let z := Rep.ofInput (id : Gauge × Br → _)
  let m := z.first.Numerals_stepAt z.second
  have h := atTerm m.out.pr (pairTerm ha hb)
  unfold m z at h
  simp only [stepAt_eval,Rep_first_M,Rep_second_M,Rep_ofInput_M,fstPair,sndPair] at h
  exact h

theorem endTreeTerm (ha : Term a) (hb : Term b) :
    Term (fun x => endTree (a x) (b x)) := by
  let z := Rep.ofInput (id : Gauge × E → _)
  let m := z.first.Gauge_endTree z.second
  have h := atTerm m.out.pr (pairTerm ha hb)
  unfold m z at h
  simp only [end_eval,Rep_first_M,Rep_second_M,Rep_ofInput_M,fstPair,sndPair] at h
  exact h

theorem viewTerm (ha : Term a) (hb : Term b) :
    Term (fun x => view (a x) (b x)) := by
  let z := Rep.ofInput (id : Gauge × E → _)
  let m := z.first.Gauge_view z.second
  have h := atTerm m.out.pr (pairTerm ha hb)
  unfold m z at h
  simp only [view_eval,Rep_first_M,Rep_second_M,Rep_ofInput_M,fstPair,sndPair] at h
  exact h

#print axioms moveTerm
#print axioms stepAtTerm
#print axioms resultTerm
end StockSponsor.PRA.Delayed.Linked

import StockSponsorPRADelayedPortPeel

/-! Exact numerical Plan made by the historical selected guard quotation.
The pinned coordinate is unchanged by peeling; the new internal body
is prepended, hence the actual use is at successor of the old slot. -/
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false
namespace StockSponsor.PRA.Delayed.PortPeel
open Aperture.PRA
open StockSponsor.Static (Rep)
open RichGentzen (Tree Br)
variable {M : Type} [Ops M] [Model M]

private theorem plus_one {X : Type} {u i : X → Nat} (d : Rep u i) (w : M) :
    at1 (d.sum (Rep.K 1)).out.pr w = S (at1 d.out.pr w) := by
  change at1 (d.out.plus (Rep.K (u:=u) 1).out).pr w = _
  rw [Calc_plus_M,Rep_K_M,lit_one,O,addS,addZ]

theorem pin_word {X : Type} {u i : X → Nat} {p : X → Tree} {C : X → Br}
    (d : Rep u i) (z : Rep u C) (h : Rep u p) (w : M) :
    let r := peel (at1 h.out.pr w)
    let e := G r
    let tail := Aperture.PRA.F (peel (Aperture.PRA.F r))
    at1 (d.Port_pin z h).out.pr w =
      familyM Z (extendM (S (at1 d.out.pr w)) selectBodyM
        (fromTreeM tail (consN (sPosM e) (consN (sNegM e) (at1 z.out.pr w))))) := by
  intro r e tail
  unfold Rep.Port_pin
  dsimp only [id]
  simp only [Rep_StockSponsor_family_M,Rep_StockSponsor_extend_M,
    Rep_StockSponsor_selectBody_M,Rep_K_M,lit_zero,plus_one,Rep_Static_fromTree_M,
    Rep_cons_M,Rep_Signed_pos_M,Rep_Signed_neg_M,Rep_first_M,Rep_second_M,from_rep,r,e,tail]

theorem pin_fresh_allT {X : Type} {u i : X → Nat} {t : X → Tree} {C : X → Br}
    (d : Rep u i) (z : Rep u C) (h : Rep u t) (w s a n v p : M)
    (literal : at1 h.out.pr w = trFreshM s a n (trAllTM s a v p)) :
    let e := plugM (ePM s n) Z a
    at1 (d.Port_pin z h).out.pr w =
      familyM Z (extendM (S (at1 d.out.pr w)) selectBodyM
        (fromTreeM p (consN (sPosM e) (consN (sNegM e) (at1 z.out.pr w))))) := by
  intro e
  rw [pin_word,literal]
  simp only [fresh,allT,fstPair,sndPair,e]

#print axioms pin_word
#print axioms pin_fresh_allT
end StockSponsor.PRA.Delayed.PortPeel

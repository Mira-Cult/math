import StockSponsorPRADelayedWorkSound

/-!
**Search terms** · job coverage | finite induction requests | induction over actual height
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

variable {P Q : M → Prop} {D n : M}

open NumberRank (runc)
variable {p t v H T : M}
noncomputable section

theorem oldLeftTerm (ha : Term a) (hb : Term b) (hc : Term c) :
    Term (fun x => oldLeft (a x) (b x) (c x)) :=
  pairTerm (startTerm hb (secondTerm (startAtTerm hb (oldAtTerm hb (wordTerm 2 ha) hc))))
    (endTreeTerm hb (.par eZeroM))

theorem oldRightTerm (ha : Term a) (hb : Term b) (hc : Term c) :
    Term (fun x => oldRight (a x) (b x) (c x)) := by
  have fr := oldAtTerm hb (wordTerm 2 ha) hc
  have v := indAtTerm hb fr
  exact pairTerm (advanceTerm hb v (secondTerm (stepAtTerm hb fr))) (endTreeTerm hb (succTerm v))

theorem succJobTerm (ha : Term a) (hb : Term b) (hc : Term c) :
    Term (fun x => succJob (a x) (b x) (c x)) :=
  advanceTerm hb (wordTerm 1 (wordTerm 2 ha))
    (secondTerm (resultTerm (workTerm (wordTerm 2 ha) hb hc)))

abbrev Checks (D n : M) (P Q : M → Prop) := Covers (Valid D n P Q) measure

omit [Model M] in
theorem request {f : M → M} (h : Term f) :
    Checks D n P Q (fun x => Ticket D n P Q (measure x) (f x)) :=
  single h

theorem Setup.both (u : Setup D n P Q) {A B : M → Prop}
    (l : Checks D n P Q A) (r : Checks D n P Q B) : Checks D n P Q (fun x => A x ∧ B x) :=
  Covers.both (validQF D n u.hp u.hq) measure_term l r

theorem Setup.requests (u : Setup D n P Q) (ha : Term a) (hb : Term b) (hc : Term c) (hd : Term d) :
    Checks D n P Q (fun x => Requests D n P Q (measure x) (a x) (b x) (c x) (d x)) := by
  have v := succJobTerm ha hb hc
  have l := wordTerm 2 ha
  have r := wordTerm 3 ha
  exact u.both (request (oldLeftTerm ha hb hc))
    (u.both (request (oldRightTerm ha hb hc))
    (u.both (request (pairTerm (startTerm hb hc) hd))
    (u.both (request (pairTerm (workTerm l hb hc) (completeTerm (resultTerm v) hd)))
    (u.both (request (pairTerm v hd))
    (u.both (request (pairTerm (workTerm r (layerTerm 1 l hb) hc) hd))
      (request (pairTerm (workTerm r (layerTerm 2 l hb) hc) hd)))))))

theorem Setup.all (u : Setup D n P Q) : ∀ x, Valid D n P Q x := by
  have fa : Term (fun x : M => F (G (F x))) := by unfold F G; pra_matrix
  have gb : Term (fun x : M => G (G (F x))) := by unfold F G; pra_matrix
  have fb : Term (fun x : M => F (G (G (F x)))) := by unfold F G; pra_matrix
  have gc : Term (fun x : M => G (G (G (F x)))) := by unfold F G; pra_matrix
  have gt : Term (G (M:=M)) := by unfold G; pra_matrix
  have l := u.both (request (addBaseTerm fa gb gt)) (request (mulBaseTerm fa gb gt))
  have r := u.both (request (addNextTerm (wordTerm 4 fa) (wordTerm 1 (wordTerm 3 fa)) fb gc gt))
    (u.both (request (mulNextTerm fa fb gc gt))
      (request (addNextTerm (wordTerm 4 fa) (wordTerm 3 fa) fb gc gt)))
  refine Covers.induct (validQF D n u.hp u.hq) measure_term
    ((u.both l (u.both r (u.requests fa fb gc gt))).map ?_)
  intro x calls
  obtain ⟨j,T,rfl⟩ : ∃ j T, x = pairN j T := ⟨_,_,(StockPairRaw.pair_eta x).symm⟩
  obtain ⟨i,y,z,rfl⟩ : ∃ i y z, j = pairN i (pairN y z) :=
    ⟨_,_,_,by rw [StockPairRaw.pair_eta,StockPairRaw.pair_eta]⟩
  simp only [Valid,measure,fstPair,sndPair] at calls ⊢
  obtain ⟨⟨sl,sr⟩,⟨al,ar,ac⟩,w⟩ := calls
  refine ⟨?_,?_,?_⟩
  · intro e
    subst i
    change Ticket _ _ _ _ (at1 height (start y z)) _ at sl sr
    rw [rank_start] at sl sr
    exact u.starting y z T sl sr
  · intro e
    subst i
    have rank : at1 height (pairN O (pairN y z)) = load y := by
      rw [← StockPairRaw.pair_eta z]
      exact rank_advance ..
    rw [rank] at al ar ac
    exact u.advancing y _ _ T al ar ac
  intro e
  subst i
  have rank : at1 height (pairN (lit 2) (pairN y z)) = runc (load (F z)) y := by
    conv => lhs; rw [← StockPairRaw.pair_eta z]
    exact work_rank ..
  rw [rank] at w
  exact u.working y _ _ T w

#print axioms Setup.requests
#print axioms Setup.all
end
end StockSponsor.PRA.Delayed.Linked

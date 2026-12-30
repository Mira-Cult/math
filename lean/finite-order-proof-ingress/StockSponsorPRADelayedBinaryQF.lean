import StockSponsorPRADelayedStrong

/-!
**Search terms** · quantifier-free binary induction | changing parameters |
decreasing rank | primitive recursive counterexample path
-/
set_option autoImplicit false
set_option warningAsError true
namespace StockSponsor.PRA.Delayed
open Aperture.Bridge (PR)
open Aperture.PRA
open Aperture.Code (one two inc chooseZero)
variable {M : Type} [Ops M]

theorem termAt {a b : M → M} (h : Term a) (k : Term b) :
    Term (fun x => a (b x)) := by
  induction h with
  | arg => exact k
  | par c => exact .par _
  | call f _ ih => exact Term.call f ih

theorem qfAt {p : M → Prop} {b : M → M} (h : QF p) (k : Term b) :
    QF (fun x => p (b x)) := by
  induction h with
  | eq l r => exact .eq (termAt l k) (termAt r k)
  | bot => exact .bot
  | imp _ _ l r => exact .imp l r
  | conj _ _ l r => exact .conj l r
  | disj _ _ l r => exact .disj l r

variable [Model M]

private def tracePR (f : PR 2) : PR 3 :=
  .recN (.proj 0) (two f (.proj 0) (.proj 3))

private theorem traceZ (f : PR 2) (x e : M) : at3 (tracePR f) Z x e = x := by
  unfold at3 tracePR
  rw [Equations.recZ,Equations.proj]
  rfl

private theorem traceS (f : PR 2) (i x e : M) :
    at3 (tracePR f) (S i) x e = at2 f (at3 (tracePR f) i x e) e := by
  unfold at3 tracePR
  rw [Equations.recS,twoE,Equations.proj,Equations.proj]
  rfl

theorem descendQF (p : M → Prop) (r next : M → M)
    (hp : QF p) (hr : Term r) (hn : Term next)
    (step : ∀ x, ¬ p x → ¬ p (next x) ∧ r (next x) <ₚ r x) :
    ∀ x, p x := by
  obtain ⟨f,e,hf⟩ := packTerm hn
  intro x
  apply Classical.byContradiction
  intro bad
  let t := fun i => at3 (tracePR f) i x e
  have ht : Term t := by unfold t; pra_matrix
  have path : ∀ i, ¬ p (t i) ∧ i ⊕ₚ r (t i) ≤ₚ r x := by
    apply Model.induction
    · refine QF.conj (QF.imp (qfAt hp ht) QF.bot) ?_
      obtain ⟨a,b,eq⟩ := packTerm hr
      have shape : r = fun y => at2 a y b := funext fun y => (eq y).symm
      rw [shape]
      unfold t LEq
      pra_matrix
    · unfold t
      rw [traceZ,addZero]
      exact ⟨bad,leR _⟩
    intro i ih
    have hit : t (S i) = next (t i) := by unfold t; rw [traceS,hf]
    rw [hit]
    obtain ⟨b,k⟩ := step _ ih.1
    exact ⟨b,by rw [addSucc,← addS]; exact leTrans (leAddLeft _ k) ih.2⟩
  exact notLT (r x) (leTrans (leParts _ _) (path (S (r x))).2)

theorem binaryQF (p : M → Prop) (r l u : M → M)
    (hp : QF p) (hr : Term r) (hl : Term l) (hu : Term u)
    (step : ∀ x, (r (l x) <ₚ r x → p (l x)) → (r (u x) <ₚ r x → p (u x)) → p x) :
    ∀ x, p x := by
  have test : QF (fun x => r (l x) <ₚ r x → p (l x)) := by
    refine QF.imp ?_ (qfAt hp hl)
    obtain ⟨a,b,eq⟩ := packTerm hr
    obtain ⟨c,d,es⟩ := packTerm hl
    rw [show r = fun y => at2 a y b from funext fun y => (eq y).symm,
        show l = fun y => at2 c y d from funext fun y => (es y).symm]
    unfold LTh LEq
    pra_matrix
  obtain ⟨q,e,hq⟩ := packQF test
  let next := fun x => cond (at2 q x e) (u x) (l x)
  have hn : Term next := by
    unfold next Aperture.PRA.cond
    apply Term.call (f := switch)
    refine Fin.cases (by pra_matrix) (fun j => Fin.cases hu (fun k => Fin.cases hl (fun i => Fin.elim0 i) k) j)
  apply descendQF p r next hp hr hn
  intro x bad
  unfold next
  by_cases h : at2 q x e = Z
  · rw [h,condZ]
    have b := fun g => bad (step x ((hq x).mp h) g)
    exact ⟨fun a => b (fun _ => a),Classical.byContradiction fun n => b (fun d => False.elim (n d))⟩
  · rw [condNZ h]
    have b := fun g => h ((hq x).mpr g)
    exact ⟨fun a => b (fun _ => a),Classical.byContradiction fun n => b (fun d => False.elim (n d))⟩

#print axioms descendQF
#print axioms binaryQF
end StockSponsor.PRA.Delayed

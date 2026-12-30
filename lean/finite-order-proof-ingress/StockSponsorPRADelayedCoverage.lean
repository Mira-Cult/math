import StockSponsorPRADelayedTermInputs
import StockSponsorPRADelayedBinaryQF

/-!
**Search terms** · finite induction hypotheses | decreasing calls | quantifier-free counterexample selection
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


-- A finite conjunction of induction hypotheses can be tested by a single
-- counterexample selector. Only the conclusion of the induction must be QF.
def Below (p : M → Prop) (r : M → M) (x y : M) := r y <ₚ r x → p y

def Covers (p : M → Prop) (r : M → M) (a : M → Prop) :=
  ∃ f, Term f ∧ ∀ x, Below p r x (f x) → a x

variable {p a b : M → Prop} {r : M → M}

omit [Model M] in
theorem single {f : M → M} (h : Term f) : Covers p r (fun x => Below p r x (f x)) :=
  ⟨f,h,fun _ k => k⟩

theorem Covers.both (hp : QF p) (hr : Term r) (h : Covers p r a) (g : Covers p r b) :
    Covers p r (fun x => a x ∧ b x) := by
  obtain ⟨l,hl,hs⟩ := h
  obtain ⟨u,hu,ht⟩ := g
  have test : QF (fun x => Below p r x (l x)) := by
    refine QF.imp ?_ (qfAt hp hl)
    obtain ⟨s,e,eq⟩ := packTerm hr
    obtain ⟨c,d,es⟩ := packTerm hl
    rw [show r = fun y => at2 s y e from funext fun y => (eq y).symm,
        show l = fun y => at2 c y d from funext fun y => (es y).symm]
    unfold LTh LEq
    pra_matrix
  obtain ⟨q,e,hq⟩ := packQF test
  refine ⟨fun x => cond (at2 q x e) (u x) (l x),?_,?_⟩
  · unfold Aperture.PRA.cond
    apply Term.call (f := switch)
    refine Fin.cases (by pra_matrix) (fun j => Fin.cases hu (fun k => Fin.cases hl (fun i => Fin.elim0 i) k) j)
  intro x k
  dsimp only at k
  by_cases z : at2 q x e = Z
  · rw [z,condZ] at k
    exact ⟨hs x ((hq x).mp z),ht x k⟩
  rw [condNZ z] at k
  exact False.elim (z ((hq x).mpr k))

omit [Model M] in
theorem Covers.map (h : Covers p r a) (g : ∀ x, a x → b x) : Covers p r b := by
  obtain ⟨l,hl,hs⟩ := h
  exact ⟨l,hl,fun x v => g x (hs x v)⟩

theorem Covers.induct (hp : QF p) (hr : Term r) (h : Covers p r p) : ∀ x, p x := by
  obtain ⟨l,hl,hs⟩ := h
  apply descendQF p r l hp hr hl
  intro x bad
  have b := fun g => bad (hs x g)
  exact ⟨fun a => b (fun _ => a),Classical.byContradiction fun n => b (fun d => False.elim (n d))⟩

#print axioms Covers.both
#print axioms Covers.induct
end StockSponsor.PRA.Delayed.Linked

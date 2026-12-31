import OrdinalAnalysisAdaptersBuchholzFiniteOrder436.HenkinCostDecoratedFollow
set_option autoImplicit false
open scoped Classical
namespace FiniteOrderAnalysis.HenkinCostAccessibility
open Z3Source Z3Source.Diagram
open Aperture.Bridge Aperture.Formula Aperture.Names Aperture.Names.Mixed
open Aperture.Names.Mixed.Numerics
open FiniteOrderAnalysis.HenkinDefinableOrders FiniteOrderAnalysis.HenkinOrderProduct
open FiniteOrderAnalysis.HenkinNumericRecursion FiniteOrderAnalysis.HenkinPRAModel
open FiniteOrderAnalysis.HenkinOrderClosure FiniteOrderAnalysis.HenkinWordOrder
open FiniteOrderAnalysis.HenkinDecoratedWords
open FiniteOrderAnalysis.HenkinCollapseWellFounded
open Aperture.Code
open FiniteTrace.LazyNumeric
open Aperture.PRA (Z)
noncomputable section
variable {B : Base}
theorem fieldSeen (i : Nat) {Y : Type} {a : Y→Assign.Map} {x : Y→Q B} (tx : Term a x) :
    Term a (fun y=>fieldM i (x y)) := by
  have h := Term.one (field i (.proj 0)) tx
  change Term a (fun y=>Aperture.PRA.at1 (field i (.proj 0)) (x y)) at h
  have e (x : Q B) : Aperture.PRA.at1 (field i (.proj 0)) x=fieldM i x := by
    unfold Aperture.PRA.at1
    rw [fieldE',Aperture.PRA.Equations.proj]
    rfl
  simpa only [e] using h

def markAlphabet (M : Membership B) (P : Q B→Prop) (a : Q B) :=
  fieldM 0 a=Z ∨ M.supports P (fieldM 1 a)

theorem markAlphabetVisible (M : Membership B) {P : Q B→Prop} (pv : UnaryVisible B P) :
    UnaryVisible B (markAlphabet M P) := by
  intro Y a w hr tw
  exact Form.disj (same (fieldSeen 0 tw) (Term.fixed hr Z)) (M.supportsSeen pv hr (fieldSeen 1 tw))

def MarkBefore {r : Q B→Q B→Prop} (C : Lex false r) (a b : Q B) :=
  fieldM 0 a<fieldM 0 b ∨ (fieldM 0 a=fieldM 0 b ∧
    ((fieldM 0 b=Z ∧ fieldM 1 a<fieldM 1 b) ∨
    (fieldM 0 b≠Z ∧ Alphabet.before C (fieldM 1 a) (fieldM 1 b))))

theorem markBeforeVisible {r : Q B→Q B→Prop} (C : Lex false r) : BinaryVisible B (MarkBefore C) := by
  intro Y a x y hr tx ty
  let tx0:=fieldSeen 0 tx
  let ty0:=fieldSeen 0 ty
  let tx1:=fieldSeen 1 tx
  let ty1:=fieldSeen 1 ty
  let z:=same ty0 (Term.fixed hr Z)
  exact Form.disj (seenLt tx0 ty0) (Form.conj (same tx0 ty0)
    (Form.disj (Form.conj z (seenLt tx1 ty1)) (Form.conj z.neg (Alphabet.visible C hr tx1 ty1))))

theorem markAlphabetWF (M : Membership B) {P : Q B→Prop} {r : Q B→Q B→Prop}
    (C : Lex false r) (pv : UnaryVisible B P) (wf : NoBad B (Restrict P r)) :
    NoBad B (Restrict (markAlphabet M P) (MarkBefore C)) := by
  let Fiber (k a b : Q B) := if k=Z then a<b else Restrict (M.supports P) (Alphabet.before C) a b
  have hf : ∀ k,NoBad B (Fiber k) := by
    intro k
    by_cases h : k=Z
    · simpa [Fiber,h] using natNoBad B
    · simpa [Fiber,h] using Alphabet.wellFounded M C pv wf
  have h:=dependentLexMapNoBad (u:=fieldM 0) (v:=fieldM 1)
    (fun _ t=>fieldSeen 0 t) (fun _ t=>fieldSeen 1 t) (natNoBad B) hf
  apply NoBad.mono h
  intro a b hb
  rcases hb with ⟨ha,hb,h⟩
  rcases h with h|⟨eq,h⟩
  · exact .inl h
  · refine .inr ⟨eq,?_⟩
    rcases h with ⟨k,h⟩|⟨k,h⟩
    · simpa [Fiber,eq,k] using h
    · have ka : fieldM 0 a≠Z := fun e=>k (eq.symm.trans e)
      rcases ha with ha|ha
      · exact False.elim (ka ha)
      rcases hb with hb|hb
      · exact False.elim (k hb)
      simpa [Fiber,eq,k] using (show Restrict (M.supports P) (Alphabet.before C) (fieldM 1 a) (fieldM 1 b) from ⟨ha,hb,h⟩)
#print axioms markAlphabetWF
end
end FiniteOrderAnalysis.HenkinCostAccessibility

import FiniteOrderAnalysis.HenkinLeastRows

/-! The precise indexed row guards used in Buchholz-style row induction,
built directly from the represented numerical tests for legality,
generator dominance and first-occurrence generator membership. Finite
indices n are encoded by n+1, and 0 is the top index ω. -/
set_option autoImplicit false
open scoped Classical
namespace FiniteOrderAnalysis.HenkinIndexedRows
open Z3Source Z3Source.Diagram
open Aperture.Bridge Aperture.Formula Aperture.Names Aperture.Names.Mixed
open Aperture.Names.Mixed.Numerics
open FiniteOrderAnalysis.HenkinNumericRecursion FiniteOrderAnalysis.HenkinOrderProduct
open FiniteOrderAnalysis.HenkinDefinableOrders FiniteOrderAnalysis.HenkinSetRecursion
open FiniteOrderAnalysis.HenkinLeastRows
noncomputable section
variable {B : Base}

structure Programs where
  legal : PR 1
  dominance : PR 2
  generator : PR 3
  before : PR 2

def Legal (B : Base) (p : Programs) (t : Q B) := one p.legal t = S 0
def O (B : Base) (p : Programs) (i t : Q B) := two p.dominance i t = S 0
def F (B : Base) (p : Programs) (i t u : Q B) :=
  eval B p.generator (addArg t (addArg i (addArg u Fin.elim0))) = S 0
def LT (B : Base) (p : Programs) (s t : Q B) := two p.before s t = S 0

theorem legalSeen (p : Programs) : UnaryVisible B (Legal B p) := by
  intro Y a t hr xt
  exact same (Term.one p.legal xt) (Term.fixed hr (S 0))

theorem dominanceSeen (p : Programs) : BinaryVisible B (O B p) := by
  intro Y a i t hr it xt
  exact same (Term.two p.dominance it xt) (Term.fixed hr (S 0))

theorem beforeSeen (p : Programs) : BinaryVisible B (LT B p) := by
  intro Y a s t hr st xt
  exact same (Term.two p.before st xt) (Term.fixed hr (S 0))

theorem generatorSeen (p : Programs) {Y : Type} {a : Y→Assign.Map}
    {i t u : Y→Q B} (hr : Rich a) (it : Term a i) (xt : Term a t) (ut : Term a u) :
    Form B.table a (fun y=>F B p (i y) (t y) (u y)) := by
  apply same _ (Term.fixed hr (S 0))
  apply Term.application p.generator
  intro k
  cases k using Fin.cases with
  | zero => exact xt
  | succ k =>
    cases k using Fin.cases with
    | zero => exact it
    | succ k =>
      cases k using Fin.cases with
      | zero => exact ut
      | succ k => exact Fin.elim0 k

def Guard (B : Base) (p : Programs) (G : Nat) (i t : Q B) :=
  Legal B p t ∧ O B p (S i) t ∧
    ∀ j, j<i → ∀ u, F B p (S j) t u → VGraph B G j u

def TopGuard (B : Base) (p : Programs) (G : Nat) (t : Q B) :=
  Legal B p t ∧ O B p 0 t ∧
    ∀ j u, F B p (S j) t u → VGraph B G j u

theorem guardSeen (p : Programs) : RowVisible B (Guard B p) := by
  intro Y a G i t hr Gt it xt
  refine Form.conj (legalSeen p hr xt) (Form.conj (dominanceSeen p hr (Term.next it) xt) ?_)
  apply allQ
  have jt := Term.here B a
  apply Form.arr (seenLt jt it.old)
  apply allQ
  have ut := Term.here B (ext .nat a)
  exact Form.arr (generatorSeen p ((hr.next _).next _) (Term.next jt.old) xt.old.old ut)
    (graphSeen Gt.old.old jt.old ut)

theorem guardLocal (p : Programs) : Local B (Guard B p) := by
  intro G H i he t
  exact ⟨fun h=>⟨h.1,h.2.1,fun j hj u hu=>(he j hj u).mp (h.2.2 j hj u hu)⟩,
    fun h=>⟨h.1,h.2.1,fun j hj u hu=>(he j hj u).mpr (h.2.2 j hj u hu)⟩⟩

theorem topGuardSeen (p : Programs) (G : Nat) : UnaryVisible B (TopGuard B p G) := by
  intro Y a t hr xt
  refine Form.conj (legalSeen p hr xt) (Form.conj (dominanceSeen p hr (Term.fixed hr 0) xt) ?_)
  apply allQ
  apply allQ
  have jt := Term.old (s:=.nat) (Term.here B a)
  have ut := Term.here B (ext .nat a)
  have rich := (hr.next .nat).next .nat
  exact Form.arr (generatorSeen p rich (Term.next jt) xt.old.old ut)
    (graphSeen (rich .real G) jt ut)

theorem omegaRows (p : Programs) :
    ∃ G A, (∀ i t, VGraph B G i t ↔ Least B (Guard B p G i) (LT B p) t) ∧
      (∀ t, Mem B A t ↔ Least B (TopGuard B p G) (LT B p) t) := by
  obtain ⟨G,hG⟩ := rowBank (guardSeen p) (guardLocal p) (beforeSeen p)
  obtain ⟨A,hA⟩ := topRow (topGuardSeen p G) (beforeSeen p)
  exact ⟨G,A,hG,hA⟩

#print axioms omegaRows
end
end FiniteOrderAnalysis.HenkinIndexedRows

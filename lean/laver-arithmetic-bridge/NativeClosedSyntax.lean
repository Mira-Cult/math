import NativeIterationCandidate
namespace NativeLongAsk.FinitePlan.Numeric
open Z3Source Z3Source.Diagram
open Aperture.Names Aperture.Names.Mixed Aperture.Names.Mixed.Numerics
open Aperture.Bridge Aperture.Code Aperture.Formula
noncomputable section
variable {B : Base}

/-- Closure at a binder cutoff is witnessed by invariance of all actual
capture-avoiding shifts and substitutions at or beyond that cutoff.
There is no appeal to a standard-model syntax traversal. -/
def TyClosed (t e : Q B) : Prop :=
  ∀ d : Q B, e ≤ d →
    (∀ δ u : Q B, Canon .ty u → TyShiftN t u d δ → t=u) ∧
    (∀ s u : Q B, Canon .ty u → TySubN s t u d → t=u)

def TmClosed (t d e : Q B) : Prop :=
  (∀ d' e' : Q B, d ≤ d' → e ≤ e' →
    ∀ δ ε u : Q B, Canon .term u → TmShiftN t u d' δ e' ε → t=u) ∧
  (∀ d' : Q B, d ≤ d' → ∀ s e' u : Q B, Canon .term u → TmSubN s t u d' e' → t=u) ∧
  (∀ e' : Q B, e ≤ e' → ∀ s u : Q B, Canon .term u → TmTySubN s t u e' → t=u)

def ClosedValue (t : Q B) : Prop := CValue t ∧ TmClosed t Aperture.PRA.Z Aperture.PRA.Z

theorem witnessTyClosed {Y : Type} {a : Y → Assign.Map} {t e : Y → Q B}
  (rich : Rich a) (tt : Term a t) (te : Term a e) :
    Form B.table a (fun y => TyClosed (t y) (e y)) := by
  apply allQ
  apply Form.arr
  · exact witnessLe te.old (Term.here B _)
  · apply Form.conj
    · apply allQ
      apply allQ
      apply Form.arr
      · exact witnessCanon (fun t n => (rich t n).old.old.old) .ty (Term.here B _)
      · apply Form.arr
        · exact witnessTyShift (fun t n => (rich t n).old.old.old) tt.old.old.old (Term.here B _)
            (Term.here B a).old.old (Term.here B (ext .nat a)).old
        · exact same tt.old.old.old (Term.here B _)
    · apply allQ
      apply allQ
      apply Form.arr
      · exact witnessCanon (fun t n => (rich t n).old.old.old) .ty (Term.here B _)
      · apply Form.arr
        · exact witnessTySub (fun t n => (rich t n).old.old.old) (Term.here B (ext .nat a)).old
            tt.old.old.old (Term.here B _) (Term.here B a).old.old
        · exact same tt.old.old.old (Term.here B _)

theorem witnessTmClosed {Y : Type} {a : Y → Assign.Map} {t d e : Y → Q B}
  (rich : Rich a) (tt : Term a t) (td : Term a d) (te : Term a e) :
    Form B.table a (fun y => TmClosed (t y) (d y) (e y)) := by
  apply Form.conj
  · apply allQ
    apply allQ
    apply Form.arr
    · exact witnessLe td.old.old (Term.here B a).old
    · apply Form.arr
      · exact witnessLe te.old.old (Term.here B _)
      · apply allQ
        apply allQ
        apply allQ
        apply Form.arr
        · exact witnessCanon (fun t n => (rich t n).old.old.old.old.old) .term (Term.here B _)
        · apply Form.arr
          · exact witnessTmShift (fun t n => (rich t n).old.old.old.old.old) tt.old.old.old.old.old
              (Term.here B _) ((Term.here B a).old.old.old.old)
              ((Term.here B (ext .nat (ext .nat a))).old.old)
              ((Term.here B (ext .nat a)).old.old.old)
              ((Term.here B (ext .nat (ext .nat (ext .nat a)))).old)
          · exact same tt.old.old.old.old.old (Term.here B _)
  · apply Form.conj
    · apply allQ
      apply Form.arr
      · exact witnessLe td.old (Term.here B _)
      · apply allQ
        apply allQ
        apply allQ
        apply Form.arr
        · exact witnessCanon (fun t n => (rich t n).old.old.old.old) .term (Term.here B _)
        · apply Form.arr
          · exact witnessTmSub (fun t n => (rich t n).old.old.old.old)
              ((Term.here B (ext .nat a)).old.old) tt.old.old.old.old (Term.here B _)
              ((Term.here B a).old.old.old) ((Term.here B (ext .nat (ext .nat a))).old)
          · exact same tt.old.old.old.old (Term.here B _)
    · apply allQ
      apply Form.arr
      · exact witnessLe te.old (Term.here B _)
      · apply allQ
        apply allQ
        apply Form.arr
        · exact witnessCanon (fun t n => (rich t n).old.old.old) .term (Term.here B _)
        · apply Form.arr
          · exact witnessTmTySub (fun t n => (rich t n).old.old.old)
              ((Term.here B (ext .nat a)).old) tt.old.old.old (Term.here B _) ((Term.here B a).old.old)
          · exact same tt.old.old.old (Term.here B _)

theorem witnessClosedValue {Y : Type} {a : Y → Assign.Map} {t : Y → Q B}
    (rich : Rich a) (tt : Term a t) : Form B.table a (fun y => ClosedValue (t y)) :=
  Form.conj ((canonicalCompRelation B).valueWitness rich tt)
    (witnessTmClosed rich tt (Term.fixed rich Aperture.PRA.Z) (Term.fixed rich Aperture.PRA.Z))

theorem succLe {x y : Q B} (h : x ≤ y) : Aperture.PRA.S x ≤ Aperture.PRA.S y :=
  (praLeBridge _ _).mp (Aperture.PRA.leSucc ((praLeBridge _ _).mpr h))

theorem ltOfLtLe {x y z : Q B} (h : x <ₚ y) (h' : y ≤ z) : x <ₚ z :=
  Aperture.PRA.leTrans h ((praLeBridge _ _).mpr h')

theorem zeroLe (x : Q B) : Aperture.PRA.Z ≤ x :=
  (praLeBridge _ _).mp (Aperture.PRA.leZ x)

theorem leReflexive (x : Q B) : x ≤ x :=
  (praLeBridge _ _).mp (Aperture.PRA.leR x)

#print axioms witnessTyClosed
#print axioms witnessTmClosed
end
end NativeLongAsk.FinitePlan.Numeric

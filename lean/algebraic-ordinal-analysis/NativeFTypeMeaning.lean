import NativeInstantiatedTermSub
namespace NativeLongAsk.FinitePlan.Numeric
open Z3Source Z3Source.Diagram
open Aperture.Names Aperture.Names.Mixed Aperture.Names.Mixed.Numerics
open Aperture.Bridge Aperture.Code Aperture.Formula
noncomputable section
variable {B : Base}

inductive FType where
  | var : Nat → FType
  | arr : FType → FType → FType
  | all : FType → FType

def FType.ty : FType → Ty
  | .var i => .var i
  | .arr a b => .arr a.ty b.ty
  | .all b => .all .star b.ty

def fCN : FType := .all (.arr (.arr (.var 0) (.var 0)) (.arr (.var 0) (.var 0)))

def setExtend (A : Nat) (η : Nat → Nat) : Nat → Nat
  | 0 => A
  | i+1 => η i

def Meaning (B : Base) (η : Nat → Nat) : FType → Q B → Prop
  | .var i, v => setMem B (η i) v
  | .arr a b, f => ClosedValue f ∧
    ∀ A D : Nat, (∀ v, setMem B A v ↔ Meaning B η a v) →
      (∀ v, setMem B D v ↔ Meaning B η b v) →
      ∀ x, CValue x → setMem B A x → AppliedC D f x
  | .all b, f => ClosedValue f ∧
    ∀ a : Q B, Canon .ty a → TyClosed a Aperture.PRA.Z →
      ∀ A D : Nat, ClosedCandidate (B:=B) A →
        (∀ v, setMem B D v ↔ Meaning B (setExtend A η) b v) → SpecAppliedC D f a

def MeaningEq (B : Base) (η : Nat → Nat) (t : FType) (A : Nat) :=
  ∀ v, setMem B A v ↔ Meaning B η t v

theorem witnessMeaning (t : FType) {Y : Type} {a : Y → Assign.Map}
    {η : Y → Nat → Nat} {f : Y → Q B} (rich : Rich a)
    (hη : ∀ i, Atom a (.set .nat) (fun y => η y i))
    (tf : Aperture.Names.Mixed.Numerics.Term a f) :
    Form B.table a (fun y => Meaning B (η y) t (f y)) := by
  induction t generalizing Y with
  | var i => exact witnessMemberVar tf (hη i)
  | arr l r hl hr =>
    apply Form.conj
    · exact witnessClosedValue rich tf
    · apply Form.every (s:=.set .nat) B.enough
      apply Form.every (s:=.set .nat) B.enough
      apply Form.arr
      · apply allQ
        exact Form.iff
          (witnessMemberVar (Aperture.Names.Mixed.Numerics.Term.here B _) (Atom.fresh (.set .nat) a).old.old)
          (hl (fun t n => (rich t n).old.old.old) (fun i => (hη i).old.old.old)
            (Aperture.Names.Mixed.Numerics.Term.here B _))
      · apply Form.arr
        · apply allQ
          exact Form.iff
            (witnessMemberVar (Aperture.Names.Mixed.Numerics.Term.here B _) (Atom.fresh (.set .nat) (ext (.set .nat) a)).old)
            (hr (fun t n => (rich t n).old.old.old) (fun i => (hη i).old.old.old)
              (Aperture.Names.Mixed.Numerics.Term.here B _))
        · apply allQ
          apply Form.arr
          · exact (canonicalCompRelation B).valueWitness (fun t n => (rich t n).old.old.old)
              (Aperture.Names.Mixed.Numerics.Term.here B _)
          · apply Form.arr
            · exact witnessMemberVar (Aperture.Names.Mixed.Numerics.Term.here B _)
                (Atom.fresh (.set .nat) a).old.old
            · exact witnessAppliedC (fun t n => (rich t n).old.old.old)
                (Atom.fresh (.set .nat) (ext (.set .nat) a)).old tf.old.old.old
                (Aperture.Names.Mixed.Numerics.Term.here B _)
  | all b hb =>
    apply Form.conj
    · exact witnessClosedValue rich tf
    · apply allQ
      apply Form.arr
      · exact witnessCanon (fun t n => (rich t n).old) .ty (Aperture.Names.Mixed.Numerics.Term.here B _)
      · apply Form.arr
        · exact witnessTyClosed (fun t n => (rich t n).old) (Aperture.Names.Mixed.Numerics.Term.here B _)
            (Aperture.Names.Mixed.Numerics.Term.fixed (fun t n => (rich t n).old) Aperture.PRA.Z)
        · apply Form.every (s:=.set .nat) B.enough
          apply Form.every (s:=.set .nat) B.enough
          apply Form.arr
          · exact witnessClosedCandidate (fun t n => (rich t n).old.old.old)
              (Atom.fresh (.set .nat) (ext .nat a)).old
          · apply Form.arr
            · apply allQ
              exact Form.iff (witnessMemberVar (Aperture.Names.Mixed.Numerics.Term.here B _)
                  (Atom.fresh (.set .nat) (ext (.set .nat) (ext .nat a))).old)
                (hb (fun t n => (rich t n).old.old.old.old) (by
                  intro i; cases i with
                  | zero => exact (Atom.fresh (.set .nat) (ext .nat a)).old.old
                  | succ i => exact (hη i).old.old.old.old)
                  (Aperture.Names.Mixed.Numerics.Term.here B _))
            · exact witnessSpecAppliedC (fun t n => (rich t n).old.old.old) (Atom.fresh (.set .nat) _)
                tf.old.old.old (Aperture.Names.Mixed.Numerics.Term.here B a).old.old

theorem meaningExists (η : Nat → Nat) (t : FType) : ∃ A, MeaningEq B η t A := by
  have h : Predicate B (Meaning B η t) := witnessMeaning t (root.next _)
    (fun i => (Atom.fixed (.set .nat) (η i)).old) (Aperture.Names.Mixed.Numerics.Term.here B _)
  obtain ⟨A,hA⟩ := h.comprehension B.enough
  exact ⟨A,fun f => by unfold setMem; simpa only [lit_raw] using hA (raw f)⟩

theorem meaningClosed (η : Nat → Nat) (hη : ∀ i, ClosedCandidate (B:=B) (η i)) (t : FType)
    (v : Q B) (h : Meaning B η t v) : ClosedValue v := by
  cases t with
  | var i => exact hη i v h
  | arr a b => exact h.1
  | all b => exact h.1

theorem meaningCandidateClosed (η : Nat → Nat) (hη : ∀ i, ClosedCandidate (B:=B) (η i))
    (t : FType) (A : Nat) (hA : MeaningEq B η t A) : ClosedCandidate (B:=B) A :=
  fun v hv => meaningClosed η hη t v ((hA v).mp hv)

theorem meaningArr (η : Nat → Nat) (a b : FType) (A D E : Nat)
    (hA : MeaningEq B η a A) (hD : MeaningEq B η b D)
    (hE : MeaningEq B η (.arr a b) E) : ClosedArrEq (B:=B) A D E := by
  intro f
  constructor
  · intro h
    have hf := (hE f).mp h
    exact ⟨⟨hf.1.1,hf.2 A D hA hD⟩,hf.1.2⟩
  · intro h
    apply (hE f).mpr
    refine ⟨⟨h.1.1,h.2⟩,?_⟩
    intro A' D' hA' hD' x hx hxm t ht hs
    have hc := h.1.2 x hx ((hA x).mpr ((hA' x).mp hxm)) t ht hs
    exact compMonotone D D' (fun v hv => (hD' v).mpr ((hD v).mp hv)) t hc

#print axioms witnessMeaning
#print axioms meaningExists
#print axioms meaningArr
end
end NativeLongAsk.FinitePlan.Numeric

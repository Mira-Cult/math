import NativeKindGraphBuild
namespace NativeLongAsk.FinitePlan.Numeric
open Z3Source Z3Source.Diagram
open Aperture.Names Aperture.Names.Mixed Aperture.Names.Mixed.Numerics
open Aperture.Bridge Aperture.Code Aperture.Formula
noncomputable section
variable {B : Base}

inductive HType where
  | var : Nat → Nat → HType -- de Bruijn index, finite kind level
  | arr : HType → HType → HType
  | all : Nat → HType → HType
  | lam : Nat → HType → HType
  | app : Nat → HType → HType → HType

def HType.level : HType → Nat
  | .var _ n => n
  | .lam n _ => n+1
  | _ => 0

def HType.ty : HType → Ty
  | .var i _ => .var i
  | .arr a b => .arr a.ty b.ty
  | .all n b => .all (levelKind n) b.ty
  | .lam n b => .lam (levelKind n) b.ty
  | .app _ f a => .app f.ty a.ty

/-- All graph sorts are literally admitted at the source grade; arrow
kinds are the intended finite ladder K_(n+1)=K_n→star. -/
def HWellAt (k : Nat) (ctx : Nat → Nat) : HType → Prop
  | .var i n => ctx i = n ∧ (kindSort n).level < k
  | .arr a b => a.level=0 ∧ b.level=0 ∧ HWellAt k ctx a ∧ HWellAt k ctx b
  | .all n b => (kindSort n).level < k ∧ b.level=0 ∧ HWellAt k (setExtend n ctx) b
  | .lam n b => (kindSort (n+1)).level < k ∧ b.level=0 ∧ HWellAt k (setExtend n ctx) b
  | .app n f a => (kindSort (n+1)).level < k ∧ f.level=n+1 ∧ a.level=n ∧ HWellAt k ctx f ∧ HWellAt k ctx a

abbrev HWell (B : Base) := HWellAt B.level

theorem hWellAdmitted (ctx : Nat → Nat) (t : HType) (h : HWell B ctx t) : Admitted B t.level := by
  cases t with
  | var i n => exact h.2
  | lam n b => exact h.1
  | arr a b | all n b | app n a b => exact admittedZero B

/-- Semantic equality at each finite kind is the literal equality of
the original source model at its corresponding sort. -/
def HMeaning (B : Base) (η : Nat → Nat) : HType → Nat → Prop
  | .var i n, X => Same B.table (kindSort n) (η i) X
  | .arr a b, E => ∃ A D : Nat, HMeaning B η a A ∧ HMeaning B η b D ∧ ClosedArrEq (B:=B) A D E
  | .all n b, E => ∀ f : Q B, setMem B E f ↔ ClosedValue f ∧
      ∀ a : Q B, Canon .ty a → TyClosed a Aperture.PRA.Z →
        ∀ A D : Nat, kindValid B n A → HMeaning B (setExtend A η) b D → SpecAppliedC D f a
  | .lam n b, F => kindValid B (n+1) F ∧
      ∀ A : Nat, kindValid B n A → ∀ v : Q B, kindLookup n F A v ↔
        ClosedValue v ∧ ∃ D : Nat, HMeaning B (setExtend A η) b D ∧ setMem B D v
  | .app n f a, D => ∃ F A : Nat, HMeaning B η f F ∧ HMeaning B η a A ∧
      ∀ v : Q B, setMem B D v ↔ kindLookup n F A v

theorem levelAtom {Y : Type} {a : Y → Assign.Map} {C : Y → Nat} {l n : Nat}
    (h : l=n) (hc : Atom a (kindSort n) C) : Atom a (kindSort l) C := by
  subst l; exact hc

theorem witnessHMeaning (ctx : Nat → Nat) (t : HType) (ht : HWell B ctx t)
    {Y : Type} {a : Y → Assign.Map} {η : Y → Nat → Nat} {C : Y → Nat} (rich : Rich a)
    (hη : ∀ i, Atom a (kindSort (ctx i)) (fun y => η y i)) (tc : Atom a (kindSort t.level) C) :
    Form B.table a (fun y => HMeaning B (η y) t (C y)) := by
  induction t generalizing ctx Y with
  | var i n =>
    obtain ⟨he,ha⟩ := ht
    exact Form.eq B.table ha (he ▸ hη i) tc
  | arr l r hl hr =>
    obtain ⟨el,er,hw,hw'⟩ := ht
    apply Form.some (s:=kindSort 0) (admittedZero B)
    apply Form.some (s:=kindSort 0) (admittedZero B)
    apply Form.conj
    · exact hl ctx hw (fun t n => (rich t n).old.old) (fun i => (hη i).old.old)
        (levelAtom el (Atom.fresh (kindSort 0) a).old)
    · apply Form.conj
      · exact hr ctx hw' (fun t n => (rich t n).old.old) (fun i => (hη i).old.old)
          (levelAtom er (Atom.fresh (kindSort 0) (ext (kindSort 0) a)))
      · exact witnessClosedArrEq (fun t n => (rich t n).old.old) (Atom.fresh (kindSort 0) a).old
          (Atom.fresh (kindSort 0) _) tc.old.old
  | all n b hb =>
    obtain ⟨hn,eb,hb'⟩ := ht
    apply allQ
    apply Form.iff
    · exact witnessMemberVar (Aperture.Names.Mixed.Numerics.Term.here B _) tc.old
    · apply Form.conj
      · exact witnessClosedValue (fun t n => (rich t n).old) (Aperture.Names.Mixed.Numerics.Term.here B _)
      · apply allQ
        apply Form.arr
        · exact witnessCanon (fun t n => (rich t n).old.old) .ty (Aperture.Names.Mixed.Numerics.Term.here B _)
        · apply Form.arr
          · exact witnessTyClosed (fun t n => (rich t n).old.old) (Aperture.Names.Mixed.Numerics.Term.here B _)
              (Aperture.Names.Mixed.Numerics.Term.fixed (fun t n => (rich t n).old.old) Aperture.PRA.Z)
          · apply Form.every (s:=kindSort n) hn
            apply Form.every (s:=kindSort 0) (admittedZero B)
            apply Form.arr
            · exact witnessKindValid n hn (fun t n => (rich t n).old.old.old.old)
                (Atom.fresh (kindSort n) (ext .nat (ext .nat a))).old
            · apply Form.arr
              · exact hb (setExtend n ctx) hb' (fun t n => (rich t n).old.old.old.old) (by
                  intro i; cases i with
                  | zero => exact (Atom.fresh (kindSort n) (ext .nat (ext .nat a))).old
                  | succ i => exact (hη i).old.old.old.old)
                  (levelAtom eb (Atom.fresh (kindSort 0) _))
              · exact witnessSpecAppliedC (fun t n => (rich t n).old.old.old.old)
                  (Atom.fresh (kindSort 0) _) (Aperture.Names.Mixed.Numerics.Term.here B a).old.old.old
                  (Aperture.Names.Mixed.Numerics.Term.here B (ext .nat a)).old.old
  | lam n b hb =>
    obtain ⟨hn,eb,hb'⟩ := ht
    apply Form.conj
    · exact witnessKindValid (n+1) hn rich tc
    · apply Form.every (s:=kindSort n) (admittedPrev n hn)
      apply Form.arr
      · exact witnessKindValid n (admittedPrev n hn) (fun t n => (rich t n).old) (.fresh _ _)
      · apply allQ
        apply Form.iff
        · exact witnessKindLookup n hn (fun t n => (rich t n).old.old) tc.old.old
            (Atom.fresh (kindSort n) a).old (Aperture.Names.Mixed.Numerics.Term.here B _)
        · apply Form.conj
          · exact witnessClosedValue (fun t n => (rich t n).old.old) (Aperture.Names.Mixed.Numerics.Term.here B _)
          · apply Form.some (s:=kindSort 0) (admittedZero B)
            apply Form.conj
            · exact hb (setExtend n ctx) hb' (fun t n => (rich t n).old.old.old) (by
                intro i; cases i with
                | zero => exact (Atom.fresh (kindSort n) a).old.old
                | succ i => exact (hη i).old.old.old)
                (levelAtom eb (Atom.fresh (kindSort 0) _))
            · exact witnessMemberVar (Aperture.Names.Mixed.Numerics.Term.here B (ext (kindSort n) a)).old
                (Atom.fresh (kindSort 0) _)
  | app n f x hf hx =>
    obtain ⟨hn,ef,ex,hf',hx'⟩ := ht
    apply Form.some (s:=kindSort (n+1)) hn
    apply Form.some (s:=kindSort n) (admittedPrev n hn)
    apply Form.conj
    · exact hf ctx hf' (fun t n => (rich t n).old.old) (fun i => (hη i).old.old)
        (levelAtom ef (Atom.fresh (kindSort (n+1)) a).old)
    · apply Form.conj
      · exact hx ctx hx' (fun t n => (rich t n).old.old) (fun i => (hη i).old.old)
          (levelAtom ex (Atom.fresh (kindSort n) _))
      · apply allQ
        exact Form.iff (witnessMemberVar (Aperture.Names.Mixed.Numerics.Term.here B _) tc.old.old.old)
          (witnessKindLookup n hn (fun t n => (rich t n).old.old.old)
            (Atom.fresh (kindSort (n+1)) a).old.old (Atom.fresh (kindSort n) (ext (kindSort (n+1)) a)).old
            (Aperture.Names.Mixed.Numerics.Term.here B _))

#print axioms witnessHMeaning
end
end NativeLongAsk.FinitePlan.Numeric

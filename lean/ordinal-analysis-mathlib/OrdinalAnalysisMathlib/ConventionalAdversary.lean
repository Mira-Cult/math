import OrdinalAnalysis.Conventional
import Mathlib.SetTheory.Ordinal.Basic

/-! # Negative control for conventional ordinal notation

Any well-order on the natural numbers can be disguised as a finite,
first-order syntax with a single ordinal constructor reading its rank.
The example tests the actual contracts, not a Boolean naturalness flag.
In a proof-listing example this constructor hides the listing in its
independently nominated semantic function.
-/
set_option autoImplicit false
namespace OrdinalAnalysis.ConventionalAdversary
open Ordinal
open scoped Ordinal
noncomputable section
variable (r : Nat → Nat → Prop) [IsWellOrder Nat r]

abbrev signature : OperatorSignature where
  sortCount := 2
  symbols := [⟨[],0⟩,⟨[0],0⟩,⟨[0],1⟩]

abbrev IndexTerm := OperatorTerm signature (0 : Fin signature.sortCount)
abbrev Name := OperatorTerm signature (1 : Fin signature.sortCount)

def zero : IndexTerm := .app (⟨0, by decide⟩ : signature.Symbol) (fun i => nomatch i)
def next (a : IndexTerm) : IndexTerm :=
  .app (⟨1, by decide⟩ : signature.Symbol) (by
    intro i; refine Fin.cases ?_ (fun j => Fin.elim0 j) i; exact a)
def lookup (a : IndexTerm) : Name :=
  .app (⟨2, by decide⟩ : signature.Symbol) (by
    intro i; refine Fin.cases ?_ (fun j => Fin.elim0 j) i; exact a)
def numeral : Nat → IndexTerm
  | 0 => zero
  | n+1 => next (numeral n)
def name (n : Nat) : Name := lookup (numeral n)

abbrev codingInterpretation : OperatorInterpretation signature where
  Value _ := Nat
  apply f args := by
    revert args
    refine Fin.cases ?_ (fun f' => ?_) f
    · intro _; exact 0
    · refine Fin.cases ?_ (fun f'' => ?_) f'
      · intro args; exact (args ⟨0, by decide⟩)+1
      · refine Fin.cases ?_ (fun i => Fin.elim0 i) f''
        intro args; exact args ⟨0, by decide⟩

@[simp] theorem evalNumeral (n : Nat) : codingInterpretation.eval (numeral n) = n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change codingInterpretation.eval (numeral n)+1=n+1
    rw [ih]
@[simp] theorem evalName (n : Nat) : codingInterpretation.eval (name n) = n := evalNumeral n

abbrev groundSort (s : Fin signature.sortCount) : OrdinalGroundSort :=
  Fin.cases .natural (fun _ => .ordinal) s

abbrev basis : FirstOrderOrdinalBasis signature Ordinal.{0} where
  sort := groundSort
  primitive f args := by
    revert args
    refine Fin.cases ?_ (fun f' => ?_) f
    · intro _; exact some ⟨0⟩
    · refine Fin.cases ?_ (fun f'' => ?_) f'
      · intro args; exact (args ⟨0, by decide⟩).map (fun a => ⟨a.down+1⟩)
      · refine Fin.cases ?_ (fun i => Fin.elim0 i) f''
        intro args
        exact (args ⟨0, by decide⟩).map (fun n => Ordinal.typein r n.down)

def readout (s : Fin signature.sortCount) :
    codingInterpretation.Value s → (basis r).interpretation.Value s := by
  refine Fin.cases ?_ (fun i => ?_) s
  · exact fun n => some ⟨n⟩
  · exact fun n => some (Ordinal.typein r n)

/-- A fully checked first-order interpretation for the artificial grammar.
The only ordinal operator is lookup by a natural, whose meaning is the
original order's ordinal position. -/
def firstOrder : Capability.Notation.FirstOrderOrdinalSemantics codingInterpretation (basis r) where
  readout := readout r
  commutes f args := by
    revert args
    refine Fin.cases ?_ (fun f' => ?_) f
    · intro _; rfl
    · refine Fin.cases ?_ (fun f'' => ?_) f'
      · intro _; rfl
      · refine Fin.cases ?_ (fun i => Fin.elim0 i) f''
        intro _; rfl

def normal (t : Name) : Name := name (codingInterpretation.eval t)
def notationOrder : Order Name where
  legal t := normal t = t
  before a b := r (codingInterpretation.eval a) (codingInterpretation.eval b)

/-- Even the exact normalization and comparison criterion accepts this
enumeration, not merely the new weaker first-order factorization. -/
def intrinsic : Capability.Notation.IntrinsicOperatorGeneration codingInterpretation
    (1 : Fin signature.sortCount) (fun n => some (Ordinal.typein r n))
    (· < ·) (notationOrder r) where
  normalize t := some (normal t)
  domain _ := rfl
  normal t u h := by
    have he := Option.some.inj h
    subst u
    change normal (normal t) = normal t
    simp [normal]
  legalExact t := by
    change normal t=t ↔ some (normal t)=some t
    exact ⟨congrArg some, Option.some.inj⟩
  valuePreserved t u h := by
    have he := Option.some.inj h
    subst u
    simp [normal]
  canonicalEquality a b ha hb := by
    constructor
    · intro h
      have e := (Ordinal.typein_injective r) (Option.some.inj h)
      change normal a=a at ha
      change normal b=b at hb
      exact ha.symm.trans ((congrArg name e).trans hb)
    · intro h; subst b; rfl
  compare a b v w _ _ hv hw := by
    rw [←Option.some.inj hv,←Option.some.inj hw]
    exact (Ordinal.typein_lt_typein r).symm

def natOrder : Order Nat := ⟨fun _ => True,r⟩

/-- Actual legal names are isomorphic to the arbitrary input order. -/
def canonicalIso : Capability.Notation.OrderIsomorphism (notationOrder r) (natOrder r) where
  forward := {
    embed := fun t => ⟨codingInterpretation.eval t.val,trivial⟩
    injective := by
      intro a b h
      apply Subtype.ext
      have ha : normal a.val=a.val := a.property
      have hb : normal b.val=b.val := b.property
      exact ha.symm.trans ((congrArg name (congrArg Subtype.val h)).trans hb)
    exact := fun _ _ => Iff.rfl
  }
  inverse n := ⟨name n.val,by simp [notationOrder,normal]⟩
  leftInverse t := Subtype.ext t.property
  rightInverse n := by
    apply Subtype.ext
    change codingInterpretation.eval (name n.val)=n.val
    exact evalName n.val

/-- Natural values are unrestricted; ordinal values must be below the
actual ordinal boundary. No artificial cut predicate is needed to fake
least closure. -/
def usualCut (s : Fin signature.sortCount) (bound : Ordinal.{0}) :
    OrdinalGroundSort.Value Ordinal.{0} (groundSort s) → Prop := by
  refine Fin.cases ?_ (fun _ => ?_) s
  · exact fun _ => True
  · change Ordinal.{0} → Prop
    exact fun a => a < bound

theorem closedAtType : (basis r).ClosedAt usualCut (Ordinal.type r) := by
  intro f
  refine Fin.cases ?_ (fun f' => ?_) f
  · intro _ _ _ _; trivial
  · refine Fin.cases ?_ (fun f'' => ?_) f'
    · intro _ _ _ _; trivial
    · refine Fin.cases ?_ (fun i => Fin.elim0 i) f''
      intro args a _ h
      let n := args ⟨0, by decide⟩
      change n.map (fun x => Ordinal.typein r x.down)=some a at h
      cases e:n with
      | none => simp [e] at h
      | some j =>
        rw [e] at h
        have eq : Ordinal.typein r j.down=a := Option.some.inj h
        change (show Ordinal.{0} from a) < Ordinal.type r
        rw [←eq]
        exact Ordinal.typein_lt_type r j.down

/-- The ordinary least closed ordinal of the artificial lookup constructor
is exactly the order type of the arbitrary input well-order. -/
theorem leastClosure :
    Capability.Calibration.FirstOrderLeastClosure (basis r) usualCut (· ≤ ·) (Ordinal.type r) where
  closed := closedAtType r
  least := by
    intro b h
    by_contra! hn
    obtain ⟨n,hn'⟩ := Ordinal.typein_surj r hn
    let f : signature.Symbol := ⟨2, by decide⟩
    let args : (i : Fin (signature.spec f).input.length) → Option (OrdinalGroundSort.Value Ordinal.{0} (groundSort ((signature.spec f).input.get i))) := by
      intro i; refine Fin.cases ?_ (fun j => Fin.elim0 j) i; exact some ⟨n⟩
    have hh := h f args (Ordinal.typein r n) (by
      intro i; refine Fin.cases ?_ (fun j => Fin.elim0 j) i; intro _ _; trivial) rfl
    change Ordinal.typein r n < b at hh
    rw [hn'] at hh
    exact (lt_irrefl _ hh)

#print axioms firstOrder
#print axioms intrinsic
#print axioms canonicalIso
#print axioms leastClosure
end
end OrdinalAnalysis.ConventionalAdversary

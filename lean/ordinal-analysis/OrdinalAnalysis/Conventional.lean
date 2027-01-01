import OrdinalAnalysis.Autonomous

/-! # Conventional first-order ordinal operators and their justification

The primitive basis is specified before the interpretation being audited.
A first-order factorization says elementary operations use only ordinal and
natural-number values, possibly undefined, not a functional value or
a hidden code of the entire expression. Independent mathematical definitions
of the chosen primitive functions are still a substantive requirement.
-/
set_option autoImplicit false
namespace OrdinalAnalysis
universe u v w

inductive OrdinalGroundSort
  | natural | ordinal
  deriving DecidableEq, Repr

abbrev OrdinalGroundSort.Value (Rank : Type v) : OrdinalGroundSort → Type v
  | .natural => ULift Nat
  | .ordinal => Rank

/-- Only ground values are supplied to a primitive, with an optional result
for partial ordinal operators. The sort and operation roster is the fixed
finite operator signature, not a list of proof codes. -/
structure FirstOrderOrdinalBasis (G : OperatorSignature) (Rank : Type v) where
  sort : Fin G.sortCount → OrdinalGroundSort
  primitive : (f : G.Symbol) →
    ((i : Fin (G.spec f).input.length) → Option (OrdinalGroundSort.Value Rank (sort ((G.spec f).input.get i)))) →
      Option (OrdinalGroundSort.Value Rank (sort (G.spec f).output))

abbrev FirstOrderOrdinalBasis.interpretation {G : OperatorSignature} {Rank : Type v}
    (B : FirstOrderOrdinalBasis G Rank) : OperatorInterpretation.{v} G where
  Value s := Option (OrdinalGroundSort.Value Rank (B.sort s))
  apply := B.primitive

/-- Each original primitive factors through the declared ground semantics
on every tuple of inputs. This covers arbitrary concrete numerical term
representations without demanding syntactic equality of their types. -/
structure Capability.Notation.FirstOrderOrdinalSemantics
    {G : OperatorSignature} {Rank : Type v}
    (I : OperatorInterpretation.{u} G) (B : FirstOrderOrdinalBasis G Rank) where
  readout : (s : Fin G.sortCount) → I.Value s → B.interpretation.Value s
  commutes : ∀ f args,
    readout (G.spec f).output (I.apply f args) =
      B.primitive f (fun i => readout ((G.spec f).input.get i) (args i))

theorem Capability.Notation.FirstOrderOrdinalSemantics.evalOpen_exact
    {G : OperatorSignature} {Rank : Type v} {I : OperatorInterpretation.{u} G}
    {B : FirstOrderOrdinalBasis G Rank} (H : Capability.Notation.FirstOrderOrdinalSemantics I B)
    {Γ : Fin G.sortCount → Type w} (ρ : I.Valuation Γ)
    {s : Fin G.sortCount} (t : OpenOperatorTerm G Γ s) :
    H.readout s (I.evalOpen ρ t) =
      B.interpretation.evalOpen (fun k x => H.readout k (ρ k x)) t := by
  induction t with
  | var x => rfl
  | app f args ih =>
    simp only [OperatorInterpretation.evalOpen]
    rw [H.commutes]
    congr
    funext i
    exact ih i

theorem Capability.Notation.FirstOrderOrdinalSemantics.eval_exact
    {G : OperatorSignature} {Rank : Type v} {I : OperatorInterpretation.{u} G}
    {B : FirstOrderOrdinalBasis G Rank} (H : Capability.Notation.FirstOrderOrdinalSemantics I B)
    {s : Fin G.sortCount} (t : OperatorTerm G s) :
    H.readout s (I.eval t) = B.interpretation.eval t :=
  by
    induction t with
    | var x => exact nomatch x
    | app f args ih =>
      simp only [OperatorInterpretation.eval,OperatorInterpretation.evalOpen]
      rw [H.commutes]
      congr
      funext i
      exact ih i

/-- Variables for the argument positions of a source symbol, transported
to the nominated target sorts. Repeated use of a variable in an expansion
is permitted, but no additional semantic input is introduced. -/
abbrev FirstOrderOrdinalBasis.ArgumentVariables
    {G H : OperatorSignature} (sortMap : Fin G.sortCount → Fin H.sortCount)
    (f : G.Symbol) (s : Fin H.sortCount) :=
  { i : Fin (G.spec f).input.length // sortMap ((G.spec f).input.get i) = s }

/-- The only admissible retyping of an actual ground value is transport
along equality of ground sorts. In particular, an arbitrary rank-valued
encoding of natural numbers cannot be hidden in the sort map. -/
def FirstOrderOrdinalBasis.transportValue
    {G H : OperatorSignature} {Rank : Type v}
    (B : FirstOrderOrdinalBasis G Rank) (C : FirstOrderOrdinalBasis H Rank)
    (sortMap : Fin G.sortCount → Fin H.sortCount)
    (sortExact : ∀ s, C.sort (sortMap s) = B.sort s)
    (s : Fin G.sortCount) (a : B.interpretation.Value s) :
      C.interpretation.Value (sortMap s) :=
  cast (congrArg (fun k => Option (OrdinalGroundSort.Value Rank k)) (sortExact s).symm) a

/-- A relative syntactic explanation of every proposed primitive using the
fixed, independently selected target basis. The exact law is on all ground
arguments, including partial ones. Unlike merely asserting first-order
factorization, this does not allow arbitrary new black-box operations
relative to the nominated basis. It is not an absolute naturalness test. -/
structure Capability.Operator.GroundBasisExpansion
    {G H : OperatorSignature} {Rank : Type v}
    (B : FirstOrderOrdinalBasis G Rank) (C : FirstOrderOrdinalBasis H Rank)
    (sortMap : Fin G.sortCount → Fin H.sortCount)
    (sortExact : ∀ s, C.sort (sortMap s) = B.sort s) where
  expand : (f : G.Symbol) →
    OpenOperatorTerm H (FirstOrderOrdinalBasis.ArgumentVariables sortMap f)
      (sortMap (G.spec f).output)
  exact : ∀ f args,
    B.transportValue C sortMap sortExact (G.spec f).output (B.primitive f args) =
      C.interpretation.evalOpen
        (fun k (x : FirstOrderOrdinalBasis.ArgumentVariables sortMap f k) => x.property ▸ B.transportValue C sortMap sortExact
          ((G.spec f).input.get x.val) (args x.val)) (expand f)

namespace Capability.Operator.GroundBasisExpansion
variable {G H : OperatorSignature} {Rank : Type v}
variable {B : FirstOrderOrdinalBasis G Rank} {C : FirstOrderOrdinalBasis H Rank}
variable {sortMap : Fin G.sortCount → Fin H.sortCount}
variable {sortExact : ∀ s, C.sort (sortMap s) = B.sort s}
variable (E : GroundBasisExpansion B C sortMap sortExact)

def translate {s : Fin G.sortCount} : OperatorTerm G s → OperatorTerm H (sortMap s)
  | .var x => nomatch x
  | .app f args => (E.expand f).subst
      (fun {k} (x : FirstOrderOrdinalBasis.ArgumentVariables sortMap f k) => x.property ▸ translate (args x.val))

/-- Relative expansion compiles every closed term, not merely each named
operation in isolation. Its value is unchanged, with no semantic retyping
beyond the declared equal ground sorts. -/
theorem translate_exact {s : Fin G.sortCount} (t : OperatorTerm G s) :
    B.transportValue C sortMap sortExact s (B.interpretation.eval t) =
      C.interpretation.eval (E.translate t) := by
  induction t with
  | var x => exact nomatch x
  | app f args ih =>
    simp only [translate,OperatorInterpretation.eval,OperatorInterpretation.evalOpen]
    rw [E.exact, C.interpretation.eval_subst]
    congr
    funext k x
    rcases x with ⟨i,eq⟩
    subst k
    exact ih i

end Capability.Operator.GroundBasisExpansion

/-- Closure of the independently nominated sorted domains at a boundary.
The domains may include large auxiliary ordinal sorts, as in traditional
collapsing systems. Undefined primitive results impose no obligation. -/
def FirstOrderOrdinalBasis.ClosedAt {G : OperatorSignature} {Rank : Type v}
    (B : FirstOrderOrdinalBasis G Rank)
    (cut : (s : Fin G.sortCount) → Rank → OrdinalGroundSort.Value Rank (B.sort s) → Prop)
    (bound : Rank) : Prop :=
  ∀ f args a,
    (∀ i x, args i = some x → cut ((G.spec f).input.get i) bound x) →
    B.primitive f args = some a → cut (G.spec f).output bound a

/-- Structural induction on the actual finite syntax of a closed term.
Hence a sublanguage obtained by exact basis expansion cannot escape any
closed boundary of the accepted basis. -/
theorem FirstOrderOrdinalBasis.closedEval
    {G : OperatorSignature} {Rank : Type v} {B : FirstOrderOrdinalBasis G Rank}
    {cut : (s : Fin G.sortCount) → Rank → OrdinalGroundSort.Value Rank (B.sort s) → Prop}
    {bound : Rank} (h : B.ClosedAt cut bound)
    {s : Fin G.sortCount} (t : OperatorTerm G s) (a : OrdinalGroundSort.Value Rank (B.sort s)) :
    B.interpretation.eval t = some a → cut s bound a := by
  induction t with
  | var x => exact nomatch x
  | app f args ih =>
    intro ha
    exact h f (fun i=>B.interpretation.eval (args i)) a (fun i x hx=>ih i x hx) ha

theorem Capability.Operator.GroundBasisExpansion.noEscape
    {G H : OperatorSignature} {Rank : Type v}
    {B : FirstOrderOrdinalBasis G Rank} {C : FirstOrderOrdinalBasis H Rank}
    {sortMap : Fin G.sortCount → Fin H.sortCount}
    {sortExact : ∀ s, C.sort (sortMap s) = B.sort s}
    (E : Capability.Operator.GroundBasisExpansion B C sortMap sortExact)
    {cut : (s : Fin H.sortCount) → Rank → OrdinalGroundSort.Value Rank (C.sort s) → Prop}
    {bound : Rank} (h : C.ClosedAt cut bound)
    {s : Fin G.sortCount} (t : OperatorTerm G s) (a : OrdinalGroundSort.Value Rank (C.sort (sortMap s))) :
    B.transportValue C sortMap sortExact s (B.interpretation.eval t)=some a →
      cut (sortMap s) bound a := by
  rw [E.translate_exact t]
  exact FirstOrderOrdinalBasis.closedEval h (E.translate t) a

/-- The claimed ordinal is the least boundary whose domains are closed
under the nominated first-order primitives. Unlike a rank supremum this
refers to the operations on independently given ordinal values. -/
structure Capability.Calibration.FirstOrderLeastClosure
    {G : OperatorSignature} {Rank : Type v} (B : FirstOrderOrdinalBasis G Rank)
    (cut : (s : Fin G.sortCount) → Rank → OrdinalGroundSort.Value Rank (B.sort s) → Prop)
    (le : Rank → Rank → Prop) (bound : Rank) : Prop where
  closed : B.ClosedAt cut bound
  least : ∀ a, B.ClosedAt cut a → le bound a

/-- A single source formula expresses preservation by this fixed order
operator uniformly on the nominated input family. The input and admissibility
determine which coded presentations the statement quantifies over.
This is the type-one analogue of object dilator preservation. In contrast
to a proof of an individual relative WO, the formula is one uniform
preservation assertion, not a separate proof for each argument. -/
structure Capability.Justification.ObjectOperatorPreservation
    {Input : Type w} (base : NamedBase) (F : OrderFunctor.{v})
    (input : Input → RelationalOrder.{v}) (admissible : Input → Prop)
    (truth : base.presentation.Formula → Prop) (formula : base.presentation.Formula) where
  meaning : Capability.Justification.FormulaMeaning truth formula
    (∀ i, admissible i → WellFounded (input i).lt → WellFounded (F.obj (input i)).lt)
  derivation : Capability.Justification.BaseProof base formula

theorem Capability.Justification.ObjectOperatorPreservation.toHost
    {Input : Type w} {base : NamedBase} {F : OrderFunctor.{v}}
    {input : Input → RelationalOrder.{v}} {admissible : Input → Prop}
    {truth : base.presentation.Formula → Prop} {formula : base.presentation.Formula}
    (H : Capability.Justification.ObjectOperatorPreservation base F input admissible truth formula)
    (sound : Capability.Justification.BaseSoundness base truth) :
    ∀ i, admissible i → WellFounded (input i).lt → WellFounded (F.obj (input i)).lt :=
  H.meaning.exact.mp (sound.sound H.derivation.proof formula H.derivation.accepted)

#print axioms Capability.Notation.FirstOrderOrdinalSemantics.eval_exact
#print axioms Capability.Operator.GroundBasisExpansion.translate_exact
#print axioms Capability.Operator.GroundBasisExpansion.noEscape
#print axioms Capability.Justification.ObjectOperatorPreservation.toHost
end OrdinalAnalysis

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
#print axioms Capability.Justification.ObjectOperatorPreservation.toHost
end OrdinalAnalysis

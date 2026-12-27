import Std

set_option autoImplicit false
set_option warningAsError true

namespace Gentzen.ReverseMath

/-- Fix this language and contextual checker before introducing a principle
or changing an axiom presentation. This interface is not a PR claim. -/
structure Base where
  Fm : Type
  Pf : Type
  infer : List Fm → Pf → Option Fm

/-- Independent schema instances, in the base's already fixed language. -/
structure AxiomPresentation (B : Base) where
  Instance : Type
  formula : Instance → B.Fm

/-- Only these finite, ordered source scheme instances justify the proof. -/
structure Derivation (B : Base) (P : AxiomPresentation B) (a : B.Fm) where
  uses : List P.Instance
  code : B.Pf
  exactInfer : B.infer (uses.map P.formula) code = some a

/-- Read as: every instance of Q has an actual B+P proof. -/
structure RelativeDerivabilitySpec (B : Base) (P Q : AxiomPresentation B) where
  instanceProof : (i : Q.Instance) → Derivation B P (Q.formula i)

structure ReversalSpec (B : Base) (P Q : AxiomPresentation B) where
  forward : RelativeDerivabilitySpec B P Q
  backward : RelativeDerivabilitySpec B Q P

/-- Ordered independent cut inputs for the contextual calculus B.
Repeated formulas can have different proofs/contexts; no set quotient. -/
inductive SpliceInputs (B : Base) : List B.Fm → List B.Fm → Type where
  | nil : SpliceInputs B [] []
  | cons {a : B.Fm} {Γ Δ Ξ : List B.Fm} (p : B.Pf)
      (ok : B.infer Δ p = some a) (tail : SpliceInputs B Γ Ξ) :
      SpliceInputs B (a :: Γ) (Δ ++ Ξ)

/-- An independently justified cut/substitution operation of the base.
It is not supplied by a claimed reversal or by an ordinal inequality. -/
structure ContextualSplice (B : Base) where
  splice : {Γ Δ : List B.Fm} → SpliceInputs B Γ Δ → B.Pf → B.Pf
  exactInfer : ∀ {Γ Δ : List B.Fm} (r : SpliceInputs B Γ Δ) (p : B.Pf)
    (a : B.Fm), B.infer Γ p = some a → B.infer Δ (splice r p) = some a

def instanceInputs {B : Base} {P Q : AxiomPresentation B}
    (S : RelativeDerivabilitySpec B P Q) (uses : List Q.Instance) :
    (ys : List P.Instance) × SpliceInputs B (uses.map Q.formula) (ys.map P.formula) :=
  match uses with
  | [] => ⟨[], .nil⟩
  | i :: later =>
    let p := S.instanceProof i
    let tail := instanceInputs S later
    ⟨p.uses ++ tail.1, by
      simpa only [List.map_cons, List.map_append] using
        (SpliceInputs.cons p.code p.exactInfer tail.2)⟩

def translate {B : Base} {P Q : AxiomPresentation B}
    (C : ContextualSplice B) (S : RelativeDerivabilitySpec B P Q) {a : B.Fm}
    (p : Derivation B Q a) : Derivation B P a :=
  let r := instanceInputs S p.uses
  ⟨r.1, C.splice r.2 p.code, C.exactInfer r.2 p.code a p.exactInfer⟩

def compose {B : Base} {P Q R : AxiomPresentation B}
    (C : ContextualSplice B) (h : RelativeDerivabilitySpec B P Q)
    (g : RelativeDerivabilitySpec B Q R) : RelativeDerivabilitySpec B P R :=
  ⟨fun i => translate C h (g.instanceProof i)⟩

/-- Conservation on a fixed syntactic fragment of the old language.
Distinguish this proof reconstruction from mere forward transfer. -/
structure ConservationSpec (B D : Base) (P : AxiomPresentation B)
    (Q : AxiomPresentation D) (embed : B.Fm → D.Fm) (fragment : B.Fm → Prop) where
  reflect : ∀ {a}, fragment a → Derivation D Q (embed a) → Derivation B P a

/-- Separation in a pre-specified model category, using soundness of the
same contextual checker; different model categories give different claims. -/
structure ModelSeparationSpec (B : Base) (P Q : AxiomPresentation B)
    {M : Type} (category : M → Prop) (holds : M → B.Fm → Prop) where
  model : M
  belongs : category model
  sound : ∀ Γ p a, B.infer Γ p = some a →
    (∀ b ∈ Γ, holds model b) → holds model a
  basePlusP : ∀ i : P.Instance, holds model (P.formula i)
  failedInstance : Q.Instance
  fails : ¬ holds model (Q.formula failedInstance)

theorem notRelative {B : Base} {P Q : AxiomPresentation B} {M : Type}
    {category : M → Prop} {holds : M → B.Fm → Prop}
    (s : ModelSeparationSpec B P Q category holds)
    (h : RelativeDerivabilitySpec B P Q) : False := by
  let p := h.instanceProof s.failedInstance
  apply s.fails
  apply s.sound _ _ _ p.exactInfer
  intro a mem
  have m : a ∈ p.uses.map P.formula := mem
  obtain ⟨i, _, he⟩ := List.mem_map.mp m
  rw [← he]
  exact s.basePlusP i

#print axioms translate
#print axioms compose
#print axioms notRelative
end Gentzen.ReverseMath

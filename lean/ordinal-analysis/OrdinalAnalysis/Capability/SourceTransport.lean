import OrdinalAnalysis.Operational

set_option autoImplicit false
namespace OrdinalAnalysis
open Operational

/-! Transport data are not themselves evidence. The smaller source has
its own proof/judgment types and admission, contradiction and normalization
relations. Only the runtime types are shared. -/
structure TransportSource (S : Signature) where
  Proof : Type
  Judgment : Type
  admitted : Proof → Prop
  contradiction : Proof → Prop
  infer : Proof → Option Judgment
  normal : Proof → Proof → Prop
  ordinaryWitness : ∃ p q, admitted p ∧ infer p = some q

abbrev TransportSource.signature {S : Signature} (D : TransportSource S) : Signature where
  Source := D.Proof
  Judgment := D.Judgment
  Program := S.Program
  View := S.View
  State := S.State
  Arm := S.Arm
  Port := S.Port
  Reply := S.Reply

structure SourceTranslation {S : Signature} (D : TransportSource S) where
  proof : D.Proof → S.Source
  judgment : D.Judgment → S.Judgment

/-- This policy restricts the actual underlying step relation. It cannot
create a new transition, change a reply value, or change a state. -/
structure RuntimePolicy (S : Signature) where
  allow : S.View → Label S → Bool

def RuntimePolicy.all (S : Signature) : RuntimePolicy S := ⟨fun _ _ => true⟩

abbrev Capability.Reduction.SourceAdmissionPreserved {S : Signature}
    (D : TransportSource S) (T : Target S) (F : SourceTranslation D) :=
  ∀ p, D.admitted p → T.source (F.proof p)

abbrev Capability.Reduction.SourceAdmissionReflected {S : Signature}
    (D : TransportSource S) (T : Target S) (F : SourceTranslation D) :=
  ∀ p, T.source (F.proof p) → D.admitted p

/-- Exact Option-level inference, including failed inference. -/
abbrev Capability.Reduction.SourceInferenceCommutes {S : Signature}
    (D : TransportSource S) (T : Target S) (F : SourceTranslation D) :=
  ∀ p, (D.infer p).map F.judgment = T.infer (F.proof p)

abbrev Capability.Reduction.SourceJudgmentInjective {S : Signature}
    (D : TransportSource S) (F : SourceTranslation D) :=
  ∀ j k, F.judgment j = F.judgment k → j = k

abbrev Capability.Reduction.SourceContradictionPreserved {S : Signature}
    (D : TransportSource S) (T : Target S) (F : SourceTranslation D) :=
  ∀ p, D.contradiction p → T.contradiction (F.proof p)

abbrev Capability.Reduction.FragmentPreservingCompilation {S : Signature}
    (D : TransportSource S) (M : Machine S) (F : SourceTranslation D)
    (fragment : D.Proof → S.Program → Prop) :=
  ∀ p, D.admitted p → fragment p (M.compile (F.proof p))

/-- Preservation of existence of a quiet step under a selected policy.
This is necessary to pull back the quiet branch of generic progress; an
arbitrary deletion of steps is not such a preservation theorem. -/
abbrev Capability.Reduction.PolicyQuietRetention {S : Signature}
    (D : TransportSource S) (T : Target S) (M : Machine S)
    (F : SourceTranslation D) (P : RuntimePolicy S) :=
  ∀ p x, D.admitted p → M.invariant (F.proof p) x →
    (∃ arm y, T.step (M.view x) (.quiet arm) y) →
    ∃ arm y, T.step (M.view x) (.quiet arm) y ∧ P.allow (M.view x) (.quiet arm) = true

/-- A terminal proof must be in the translated source image up to the
actual finished relation. Forward source admission alone does not imply this. -/
abbrev Capability.Reduction.SourceTerminalLift {S : Signature}
    (D : TransportSource S) (T : Target S) (M : Machine S)
    (F : SourceTranslation D) :=
  ∀ p x q, D.admitted p → M.invariant (F.proof p) x → T.finished (M.view x) q →
    ∃ q', T.finished (M.view x) (F.proof q')

/-- The smaller calculus chooses its own notion of normal result. -/
abbrev Capability.Reduction.SourceNormalizationReflected {S : Signature}
    (D : TransportSource S) (T : Target S) (F : SourceTranslation D) :=
  ∀ p q, D.admitted p → T.normal (F.proof p) (F.proof q) → D.normal p q

/-- Retaining every original legal reply at admitted invariant states is
stronger than allowing every reply of the restricted protocol. -/
abbrev Capability.Reduction.PolicyReplyRetention {S : Signature}
    (D : TransportSource S) (T : Target S) (M : Machine S)
    (F : SourceTranslation D) (P : RuntimePolicy S) :=
  ∀ p x port n, D.admitted p → M.invariant (F.proof p) x →
    T.waiting (M.view x) port → T.legalReply (M.view x) port n →
    P.allow (M.view x) (.answer port n) = true

abbrev Capability.Reduction.PolicyDriverRetention {S : Signature}
    (D : TransportSource S) {T : Target S} {M : Machine S}
    (F : SourceTranslation D) (P : RuntimePolicy S) (R : DriverSpec T M) :=
  ∀ p n, D.contradiction p →
    P.allow (M.view (R.choose (F.proof p) n)) (R.selectLabel (R.choose (F.proof p) n)) = true

end OrdinalAnalysis

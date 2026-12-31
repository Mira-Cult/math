import OrdinalAnalysis.Operational

set_option autoImplicit false
namespace OrdinalAnalysis

universe u

/-- Host mathematical implication, relative to a fixed principle and the
same independently specified legal comparison. This is not an object proof. -/
structure Capability.Justification.RelativeWellFoundedness {Code : Type u} (O : Order Code)
    (principle : Prop) : Prop where
  transfer : principle → WellFoundedSpec O

/-- Naming the chosen base is metadata; its actual syntax and checker are
the supplied presentation, not the name. -/
structure NamedBase where
  name : String
  presentation : Operational.WeakBasePresentation
  implies : presentation.Formula → presentation.Formula → presentation.Formula

/-- A separately supplied semantics for the fixed presentation. Soundness
is an explicit hypothesis (possibly conditional), not an automatic consequence
of an accepted proof code. -/
structure Capability.Justification.BaseSoundness (B : NamedBase)
    (truth : B.presentation.Formula → Prop) : Prop where
  sound : ∀ p f, B.presentation.checks p f = true → truth f
  implication : ∀ p q, truth (B.implies p q) ↔ (truth p → truth q)

/-- Relates the given formula to the given mathematical claim. The formula
is fixed before a proof is attached. -/
structure Capability.Justification.FormulaMeaning {F : Type} (truth : F → Prop)
    (formula : F) (claim : Prop) : Prop where
  exact : truth formula ↔ claim

/-- Literal object proof of the fixed conclusion in the named base. -/
abbrev Capability.Justification.BaseProof (B : NamedBase) (formula : B.presentation.Formula) :=
  ObjectProof B.presentation.checks formula

/-- Literal object proof of an implication, not a proof of its premise. -/
abbrev Capability.Justification.BaseImplication (B : NamedBase)
    (premise conclusion : B.presentation.Formula) :=
  Capability.Justification.BaseProof B (B.implies premise conclusion)

/-- The exact relative-WF certificate, with the base, order, principle,
semantics and both formulas fixed as parameters. The proof is of the
literal implication; the premise is not part of the certificate. -/
structure Capability.Justification.ObjectRelativeWF {Code : Type u} (B : NamedBase) (O : Order Code)
    (principle : Prop) (truth : B.presentation.Formula → Prop)
    (premise conclusion : B.presentation.Formula) where
  premiseMeaning : Capability.Justification.FormulaMeaning truth premise principle
  conclusionMeaning : Capability.Justification.FormulaMeaning truth conclusion (WellFoundedSpec O)
  derivation : Capability.Justification.BaseImplication B premise conclusion

/-- A stronger, unconditional literal object well-foundedness proof,
also tied to the independently nominated formula. -/
structure Capability.Justification.ObjectWF {Code : Type u} (B : NamedBase) (O : Order Code)
    (truth : B.presentation.Formula → Prop) (formula : B.presentation.Formula) where
  meaning : Capability.Justification.FormulaMeaning truth formula (WellFoundedSpec O)
  derivation : Capability.Justification.BaseProof B formula

theorem Capability.Justification.BaseImplication.transfer {B : NamedBase}
    {truth : B.presentation.Formula → Prop}
    (sound : Capability.Justification.BaseSoundness B truth) {p q : B.presentation.Formula}
    (proof : Capability.Justification.BaseImplication B p q) {P Q : Prop}
    (premise : Capability.Justification.FormulaMeaning truth p P) (conclusion : Capability.Justification.FormulaMeaning truth q Q) :
    P → Q :=
  fun h => conclusion.exact.mp
    ((sound.implication p q).mp (sound.sound proof.proof _ proof.accepted)
      (premise.exact.mpr h))

theorem Capability.Justification.RelativeWellFoundedness.ofObjectImplication
    {Code : Type u} {O : Order Code} {B : NamedBase}
    {truth : B.presentation.Formula → Prop}
    (sound : Capability.Justification.BaseSoundness B truth) {p q : B.presentation.Formula}
    (proof : Capability.Justification.BaseImplication B p q) {P : Prop}
    (premise : Capability.Justification.FormulaMeaning truth p P)
    (conclusion : Capability.Justification.FormulaMeaning truth q (WellFoundedSpec O)) :
    Capability.Justification.RelativeWellFoundedness O P :=
  ⟨proof.transfer sound premise conclusion⟩

theorem WellFoundedSpec.ofObjectProof
    {Code : Type u} {O : Order Code} {B : NamedBase}
    {truth : B.presentation.Formula → Prop}
    (sound : Capability.Justification.BaseSoundness B truth) {f : B.presentation.Formula}
    (proof : Capability.Justification.BaseProof B f) (meaning : Capability.Justification.FormulaMeaning truth f (WellFoundedSpec O)) :
    WellFoundedSpec O :=
  meaning.exact.mp (sound.sound proof.proof f proof.accepted)

theorem Capability.Justification.ObjectRelativeWF.toHost {Code : Type u} {B : NamedBase} {O : Order Code}
    {principle : Prop} {truth : B.presentation.Formula → Prop}
    {premise conclusion : B.presentation.Formula}
    (R : Capability.Justification.ObjectRelativeWF B O principle truth premise conclusion)
    (sound : Capability.Justification.BaseSoundness B truth) : Capability.Justification.RelativeWellFoundedness O principle :=
  Capability.Justification.RelativeWellFoundedness.ofObjectImplication sound R.derivation
    R.premiseMeaning R.conclusionMeaning

theorem Capability.Justification.ObjectWF.toHost {Code : Type u} {B : NamedBase} {O : Order Code}
    {truth : B.presentation.Formula → Prop} {formula : B.presentation.Formula}
    (W : Capability.Justification.ObjectWF B O truth formula) (sound : Capability.Justification.BaseSoundness B truth) :
    WellFoundedSpec O :=
  WellFoundedSpec.ofObjectProof sound W.derivation W.meaning

end OrdinalAnalysis

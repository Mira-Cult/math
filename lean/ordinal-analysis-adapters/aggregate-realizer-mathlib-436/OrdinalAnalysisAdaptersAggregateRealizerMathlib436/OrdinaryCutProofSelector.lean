import OrdinalAnalysisAdaptersAggregateRealizerMathlib436.AcceptedOrdinaryCompiler
import NativeCertificateSearch

/-! The cut proof selected is for the exact cutoff returned by the
ordinary compiler. The independent order generator and embedding
machine do not use this proof-index search. -/
set_option autoImplicit false
namespace NativeLongAsk.OrderSemantic.OpenAggregate
open Aperture.Code Aperture.Bridge Aperture.Formula Z3Source
open ModelTraversal
open NativeQuery.NativeCertificateSearch

def cutProofCode (g b : Nat) : Nat :=
  leastSearch (fun j => decide (Accepts (g+2) (paddedActual g b) j))
    (by simpa using enumerated (actualFixedCutStock g b))

theorem cutProofCodeAccepted (g b : Nat) :
    Accepts (g+2) (paddedActual g b) (cutProofCode g b) := by
  unfold cutProofCode
  exact of_decide_eq_true (leastSearchCorrect (fun j => decide (Accepts (g+2) (paddedActual g b) j)) _).1

structure CertifiedOrdinaryOutput where
  stage : Nat
  machine : RCode
  proofCode : Nat

def withCutProof (g : Nat) (o : OrdinaryClockOutput) : CertifiedOrdinaryOutput :=
  ⟨o.stage,o.machine,cutProofCode g o.stage⟩

def compileUniformCertifiedOrdinary (g d : Nat) : CertifiedOrdinaryOutput :=
  withCutProof g (compileUniformOrdinary g d)

def compileAcceptedCertifiedOrdinary (g d : Nat)
    (i : Aperture.Tier.Source.Target.Input (g+2))
    (h : ∀ a b,test i.code a b=if Aperture.KB.earlier (Aperture.Graded.cap g d true) a b then 1 else 0) :
    CertifiedOrdinaryOutput :=
  withCutProof g (compileAcceptedOrdinary g d i h)

theorem withCutProofAccepted (g : Nat) (o : OrdinaryClockOutput) :
    infer (Ctx.empty (g+2)) (decodedProof (withCutProof g o).proofCode) =
      some ⟨[],[WO (formula (paddedActual g (withCutProof g o).stage))]⟩ :=
  cutProofCodeAccepted g o.stage

theorem uniformCertifiedCutAccepted (g d : Nat) :
    infer (Ctx.empty (g+2)) (decodedProof (compileUniformCertifiedOrdinary g d).proofCode) =
      some ⟨[],[WO (formula (paddedActual g (compileUniformCertifiedOrdinary g d).stage))]⟩ :=
  withCutProofAccepted g _

theorem acceptedCertifiedCutAccepted (g d : Nat)
    (i : Aperture.Tier.Source.Target.Input (g+2))
    (h : ∀ a b,test i.code a b=if Aperture.KB.earlier (Aperture.Graded.cap g d true) a b then 1 else 0) :
    infer (Ctx.empty (g+2)) (decodedProof (compileAcceptedCertifiedOrdinary g d i h).proofCode) =
      some ⟨[],[WO (formula (paddedActual g (compileAcceptedCertifiedOrdinary g d i h).stage))]⟩ :=
  withCutProofAccepted g _

#print axioms cutProofCodeAccepted
#print axioms compileUniformCertifiedOrdinary
#print axioms uniformCertifiedCutAccepted
#print axioms acceptedCertifiedCutAccepted
end NativeLongAsk.OrderSemantic.OpenAggregate

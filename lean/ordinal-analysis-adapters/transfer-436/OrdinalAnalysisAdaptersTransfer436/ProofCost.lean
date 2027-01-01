import OrdinalAnalysis.CertificateCost
import OrdinalAnalysisAdaptersTransfer436.HilbertWitnesses
import OrdinalAnalysisAdaptersTransfer436.StockTransfer

/-! Search terms · accepted proof length | bit budget | serialized proof feasibility

Only the proof code is charged. The judgment is a fixed external input.
We keep the Stock source shared by the three finite-order analyses. -/
set_option autoImplicit false
namespace OrdinalAnalysisAdapters.ProofCost
open OrdinalAnalysis OrdinalAnalysis.CertificateCost ArithmeticWitnesses
open OrdinalAnalysisAdaptersAnalytical436

inductive Source
  | pra | pa | rca | wkl | aca | atr0 | pi11ca0 | stockAt (g : Nat)

namespace Source

def calculus : Source → Calculus
  | .pra => OrdinalAnalysisAdaptersPRA436.Certificates.calculus
  | .pa => OrdinalAnalysisAdaptersPA436.Certificates.calculus
  | .rca => OrdinalAnalysisAdaptersRCA0WKL0436.Certificates.calculus false
  | .wkl => OrdinalAnalysisAdaptersRCA0WKL0436.Certificates.calculus true
  | .aca => OrdinalAnalysisAdaptersACA0436.Certificates.calculus
  | .atr0 => OrdinalAnalysisAdaptersAnalytical436.calculus atr
  | .pi11ca0 => OrdinalAnalysisAdaptersAnalytical436.calculus pi11
  | .stockAt g => Stock.stock (g+2)

def raw (s : Source) : RawCertificates s.calculus :=
  match s with
  | .pra => Primitive.raw
  | .pa => FirstOrder.raw
  | .rca => Restricted.raw false
  | .wkl => Restricted.raw true
  | .aca => Comprehension.raw
  | .atr0 => Analytical.raw atr
  | .pi11ca0 => Analytical.raw pi11
  | .stockAt g => RawCertificates.ofCodecs (Stock.checkerExact (g+2))
      (Stock.proofCodec (g+2)) (Stock.judgmentCodec (g+2))

variable (s : Source)

theorem leastBits : Capability.Resource.LeastWitnessCost
    (accepted (C := s.calculus)) (typedCost s.raw)
    (minimum (accepted (C := s.calculus)) (typedCost s.raw)) :=
  least _ _

theorem sameSpectrum : Capability.Resource.FeasibleCostEquivalence
    (accepted (C := s.calculus)) (typedCost s.raw) (rawValid s.raw) (fun _ => bits) :=
  spectrum s.raw

theorem test (j : s.calculus.Judgment) (m : Nat) :
    feasible s.raw j m = true ↔ ∃ p, s.calculus.accepts p j ∧ bits (s.raw.proof.encode p) = m :=
  feasible_exact s.raw j m

/-- A real comprehension proof gives a nonempty cost spectrum. The
finite calculation is verified symbolically, without enumerating codes. -/
theorem stockHit (g : Nat) (i : Stock.InstanceAt (g+2)) :
    feasible (stockAt g).raw (Stock.comprehension (g+2) i)
      (bits ((Stock.proofCodec (g+2)).encode ((Stock.produce (g+2)).produce i))) = true :=
  (test _ _ _).mpr ⟨_, (Stock.produce (g+2)).accepted i, rfl⟩

end Source
end OrdinalAnalysisAdapters.ProofCost

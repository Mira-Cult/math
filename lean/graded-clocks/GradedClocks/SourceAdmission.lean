import GradedClocks.SourceCompiler
import GradedClocks.SourceReader

/-! The original source proof-to-reader input, obtained from a checked closed derivation. -/
namespace GradedClocks.Source

def inputOfClosed {n : Nat} (code : Aperture.Bridge.PR 2)
    (d : ArithmeticCalculus.ClosedDerivation n
      (Aperture.Bridge.WO (Aperture.Formula.formula code))) :
    Aperture.Tier.Source.Target.Input n :=
  ⟨code, d.proof, d.checked⟩

theorem inputOfClosed_proof {n : Nat} (code : Aperture.Bridge.PR 2)
    (d : ArithmeticCalculus.ClosedDerivation n
      (Aperture.Bridge.WO (Aperture.Formula.formula code))) :
    (inputOfClosed code d).proof = d.proof := rfl

end GradedClocks.Source

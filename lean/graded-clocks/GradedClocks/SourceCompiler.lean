import ArithmeticCalculus.Admission
import GradedClocks.Internal.ApertureTierArithmetic

/-! The actual original source compiler accepts the exact admission record
from the separate ArithmeticCalculus library. These adapters pass the original
proof and original checker equality through unchanged. -/
namespace GradedClocks.Source

def compileOpen {ctx : ArithmeticCalculus.Ctx} (d : ArithmeticCalculus.Admission ctx) :
    Aperture.Tier.Source.Proof ctx (Z3Source.Seq.ant d.conclusion) (Z3Source.Seq.suc d.conclusion) :=
  Aperture.Tier.Source.derive ctx d.proof d.checked

def compileClosed {n : Nat} {a : ArithmeticCalculus.Fm}
    (d : ArithmeticCalculus.ClosedDerivation n a) : Aperture.Tier.Source.Closed n a :=
  Aperture.Tier.Source.close n d.proof a d.checked

end GradedClocks.Source

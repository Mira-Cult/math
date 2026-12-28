import ArithmeticCalculus.Elaboration
import ArithmeticCalculus.Embedding
import ArithmeticCalculus.Builder

namespace ArithmeticCalculus.Tests
open Aperture.LK

def reflexiveImp : D := given (eq z z) fun h => h

example : (Elaboration.admitClosed 1 reflexiveImp).isSome = true := by decide
example : Z3Source.infer Z3Source.Ctx.z1 (closed reflexiveImp) =
    some ⟨[], [.imp (.eqN .zero .zero) (.eqN .zero .zero)]⟩ := by decide

#print axioms ArithmeticCalculus.Elaboration.admitClosed_exact
#print axioms ArithmeticCalculus.Elaboration.admit_retains
end ArithmeticCalculus.Tests

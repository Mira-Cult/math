import ArithmeticCalculus.Admission
import ArithmeticCalculus.Builder

/-! Optional proof-building front end. The original builder is intentionally
untrusted: its result is always submitted to the actual source checker. -/
namespace ArithmeticCalculus.Elaboration

abbrev Room := Aperture.LK.Room
abbrev Builder := Aperture.LK.D

def admit (ctx : Ctx) (d : Builder) : Option (Admission ctx) :=
  ArithmeticCalculus.admit ctx (Aperture.LK.closed d)

theorem admit_retains {ctx : Ctx} {d : Builder} {a : Admission ctx}
    (h : admit ctx d = some a) : a.proof = Aperture.LK.closed d :=
  ArithmeticCalculus.admit_retains h

def admitClosed (n : Nat) (d : Builder) : Option (ClosedDerivation n (Aperture.LK.root d).1) :=
  ArithmeticCalculus.admitClosed n (Aperture.LK.closed d) (Aperture.LK.root d).1

theorem admitClosed_exact (n : Nat) (d : Builder) :
    (admitClosed n d).isSome = true ↔
      infer (Ctx.empty n) (Aperture.LK.closed d) = some ⟨[], [(Aperture.LK.root d).1]⟩ :=
  ArithmeticCalculus.admitClosed_exact _ _ _

end ArithmeticCalculus.Elaboration

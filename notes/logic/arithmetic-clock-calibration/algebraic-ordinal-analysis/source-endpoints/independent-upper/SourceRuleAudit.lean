import NativeSourceRelPRCore
open NativeLongAsk.FinitePlan.Numeric
#eval (relCases.length, (List.range 8).map fun g => (relGroup g).length)
#eval ((forkPR).eval (Aperture.Bridge.cons 0 (Aperture.Bridge.cons 0 Fin.elim0)))
#eval ((forkPR).eval (Aperture.Bridge.cons 1 (Aperture.Bridge.cons 15 Fin.elim0)))

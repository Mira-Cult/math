import L2Logic.Syntax
import PALogic.TraceEncoding

/-! Machine-specific sentence adapters. Not a dependency of the arithmetic calculus. -/
set_option autoImplicit false

namespace L2Logic
open PALogic.Spec
open PALogic.Spec.PA

/-- Canonical `L2` arithmetic sentence for "`M` fires `(qMark, symMark)` infinitely often". -/
def infiniteMarkedBeepingSentence (M : Machine) (qMark : Nat) (symMark : Bool) : L2.Form :=
  L2.ofPA (markedBeepsInfinitelyOftenForm M qMark symMark)

/-- Canonical `L2` arithmetic sentence for "`M` fires `(qMark, symMark)` infinitely many times". -/
def infiniteMarkedBeepingManyTimesSentence (M : Machine) (qMark : Nat) (symMark : Bool) : L2.Form :=
  L2.ofPA (markedBeepsInfinitelyManyTimesForm M qMark symMark)

/-- Canonical `L2` arithmetic sentence for "`M` is not eventually silent on `(qMark, symMark)`". -/
def notEventuallySilentMarkedSentence (M : Machine) (qMark : Nat) (symMark : Bool) : L2.Form :=
  L2.ofPA (markedNotEventuallySilentForm M qMark symMark)

end L2Logic

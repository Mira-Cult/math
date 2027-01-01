import OrdinalAnalysisAdaptersSelectedArithmeticSource436.Legacy.NamedAt

/-! Exact named counterpart of the original Stock no-descending-graph
sentence, with reserved names for the stream and recursion graphs. -/
set_option autoImplicit false
namespace L2Logic.ACA0.Context
open L2Logic.L2
open PALogic.Spec.PA (Term)
open Aperture.Bridge

def legacyWOTotal : Form :=
  .all0 0 (.ex0 1 (.mem (squarePair (.var 0) (.var 1)) 1))

def legacyWOUnique : Form :=
  .all0 0 (.all0 1 (.all0 2 (.imp
    (.and (.mem (squarePair (.var 0) (.var 1)) 1) (.mem (squarePair (.var 0) (.var 2)) 1))
    (.eq (.var 1) (.var 2)))))

def legacyWOFailure (p : PR 2) : Form :=
  .ex0 0 (.ex0 1 (.ex0 2 (.and (.mem (squarePair (.var 0) (.var 1)) 1)
    (.and (.mem (squarePair (.succ (.var 0)) (.var 2)) 1)
      (.neg (legacyRepAt 3 2 p (Fin.cases (.var 2) (Fin.cases (.var 1) Fin.elim0)) (.num 1)))))))

def legacyWO (p : PR 2) : Form :=
  .all1 1 (.imp (.and legacyWOTotal legacyWOUnique) (legacyWOFailure p))

theorem legacyWOFreeSet (p : PR 2) : (legacyWO p).freeSetVars=[] := by
  simp [legacyWO,legacyWOTotal,legacyWOUnique,legacyWOFailure,Form.and,Form.ex0,Form.freeSetVars,legacyRepAtFreeSet]

#print axioms legacyWOFreeSet
end L2Logic.ACA0.Context


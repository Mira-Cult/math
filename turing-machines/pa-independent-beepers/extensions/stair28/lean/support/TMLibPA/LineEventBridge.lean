import TMLibPA.LineFormula
import TMLibPA.EventOrdinal

/-! Optional bridge to the abstract PA ordinal witness-extraction library. -/
namespace TMLibPA.LineFormula

open TMLib.Generic TMLib.Generic.Geometry
set_option autoImplicit false

def eventFormula {n k : Nat} (M : Machine n k Int LR)
    (geometry : M.geometry = Geometry.line) : TMLibPA.EventFormula (Event M) where
  formulaAt := formulaAt M
  clockOnly := formulaAt_clockOnly M
  sigma1 := formulaAt_sigma1 M
  exact := formulaAt_exact M geometry

end TMLibPA.LineFormula

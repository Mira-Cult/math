import PALogic
import L2Logic
import BuchholzOrdinals

/-!
# Shared-Library Prelude (`BuchholzBeeper.Prelude`)

Imports the shared `PALogic`, `L2Logic`, and `BuchholzOrdinals` libraries for
`BuchholzBeeper`. Downstream modules open `PALogic.Spec`, `BuchholzOrdinals`, and
`scoped BuchholzOrdinals.StrictCondBare` (`captureFin v0 u := decide (v0 ≤ u)`,
`bareKeepOne := true`).
-/
set_option autoImplicit false

namespace BuchholzBeeper

/-- The scoped `BuchholzLicense` instance matching `paired-detour59.tm` and `paired-context60.tm`. -/
abbrev strictCondBareLicense : BuchholzOrdinals.BuchholzLicense :=
  BuchholzOrdinals.StrictCondBare.license

end BuchholzBeeper

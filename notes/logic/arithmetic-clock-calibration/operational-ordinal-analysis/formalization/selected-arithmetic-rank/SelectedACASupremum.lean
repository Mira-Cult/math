import SelectedACADirect
import SelectedRankSupremum
set_option autoImplicit false
namespace SelectedArithmetic
open Ordinal
open scoped Ordinal
theorem selectedACARankLUB (full:Bool):IsLUB (selectedACARankSet full) ε₀:=
  cofinalOrdinalSetLUB _ (selectedACARankUpper full) (selectedACARankCofinal full)
theorem selectedACARankSup (full:Bool):sSup (selectedACARankSet full)=ε₀:=
  cofinalOrdinalSetSup _ (selectedACARankUpper full) (selectedACARankCofinal full)
#print axioms selectedACARankLUB
#print axioms selectedACARankSup
end SelectedArithmetic

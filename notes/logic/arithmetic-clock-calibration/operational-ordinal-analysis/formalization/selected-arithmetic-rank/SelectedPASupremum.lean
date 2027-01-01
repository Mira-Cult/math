import SelectedPADirect
import SelectedRankSupremum
set_option autoImplicit false
namespace SelectedArithmetic
open Ordinal
open scoped Ordinal
theorem selectedPARankLUB (full:Bool):IsLUB (selectedPARankSet full) ε₀:=
  cofinalOrdinalSetLUB _ (selectedPARankUpper full) (selectedPARankCofinal full)
theorem selectedPARankSup (full:Bool):sSup (selectedPARankSet full)=ε₀:=
  cofinalOrdinalSetSup _ (selectedPARankUpper full) (selectedPARankCofinal full)
#print axioms selectedPARankLUB
#print axioms selectedPARankSup
end SelectedArithmetic

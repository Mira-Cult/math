import OrdinalAnalysisAdaptersClosedOpeningReader436.OpenProgressTopOrder
import PRALogic.ModelAutomation.PackedArithmetic
set_option autoImplicit false
namespace ParameterFreeReaders.Buchholz.ID.OpenProgress
open Aperture.Bridge Aperture.PRA Aperture.Code Aperture.PRA.Packed
open Aperture.Graded.Port.Numerical
variable {M : Type} [Ops M] [Model M]
theorem topPRZero (n d : Nat) (y : M) : at2 (topPR n d) Z y=Z := by
  unfold topPR at2
  rw [chooseE,Equations.proj]
  change cond Z _ _=Z
  rw [condZ,Equations.zero]

theorem topPRSucc (n d : Nat) (x y : M) : at2 (topPR n d) (S x) (S y)=at2 (orderPR n d) x y := by
  unfold topPR
  let xs := push (S x) (push (S y) Fin.elim0)
  change eval (chooseZero (.proj 0) .zero (chooseZero (.proj 1) (inc .zero)
    (two (orderPR n d) (one pred (.proj 0)) (one pred (.proj 1))))) xs=_
  rw [chooseE,Equations.proj]
  change cond (S x) _ _=_
  rw [condS,chooseE,Equations.proj]
  change cond (S y) _ _=_
  rw [condS,twoE,oneE,oneE,Equations.proj,Equations.proj]
  change at2 (orderPR n d) (P (S x)) (P (S y))=_
  rw [predS,predS]
end ParameterFreeReaders.Buchholz.ID.OpenProgress

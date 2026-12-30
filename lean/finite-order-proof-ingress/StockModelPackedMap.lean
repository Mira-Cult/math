import StockModelInferTableAt
import SourceProofTransport.Indexed.StockIndexedUnifiedPRRawPaintRows

/-! Model equations for the exact PR vector map used by the historical
source compiler's Cut rotation emitter. -/
set_option autoImplicit false
set_option warningAsError true
namespace Aperture.PRA.StockModelPackedMap
open Bridge Code
open StockIndexedUnifiedPRRawPaintRows (mapVec mapStep)
open StockModelInferTableAt (rows result result_at earlier)
open StockActualTable (prior_model)
open StockWordFields (push_model)
open StockIndexedUnifiedPRTable (priorPR)
open StockIndexedUnifiedPRScaffold (tailPR)
variable {M : Type} [Ops M] [Model M]

theorem nil (f : PR 2) (cfg : M) : at2 (mapVec f) Z cfg = Z := by
  change result (mapStep f) cfg Z = _
  rw [result_at]
  unfold at3 mapStep
  rw [chooseE,Equations.proj]
  change cond Z _ _ = _
  rw [condZ,Equations.zero]

theorem cons (f : PR 2) (cfg a w : M) :
    at2 (mapVec f) (consN a w) cfg =
      consN (at2 f a cfg) (at2 (mapVec f) w cfg) := by
  let z := consN a w
  let v := push z (push (rows (mapStep f) cfg z) (push cfg Fin.elim0))
  have v0 : v 0 = z := rfl
  have v1 : v 1 = rows (mapStep f) cfg z := rfl
  have v2 : v 2 = cfg := rfl
  let pre : PR 3 := one second (one pred (.proj 0))
  have tailW : eval pre v = w := by
    change eval (one second (one pred (.proj 0))) v = _
    rw [oneE,oneE,Equations.proj,v0]
    exact tailCons _ _
  have prior : eval (priorPR (.proj 0) pre (.proj 1)) v = at2 (mapVec f) w cfg := by
    rw [prior_model,Equations.proj,Equations.proj,v0,v1,tailW]
    exact earlier _ _ _ _ (consGrows a w)
  change result (mapStep f) cfg z = _
  rw [result_at]
  change eval (mapStep f) v = _
  unfold mapStep
  rw [chooseE,Equations.proj,v0,condNZ (show z ≠ Z from Equations.nz _),push_model,twoE,
    oneE,oneE,Equations.proj,Equations.proj,v0,v2,prior]
  change consN (at2 f (head z) cfg) (at2 (mapVec f) w cfg) = _
  rw [show head z = a from headCons _ _]

@[simp] theorem two (f : PR 2) (cfg a b : M) :
    at2 (mapVec f) (consN a (consN b Z)) cfg =
      consN (at2 f a cfg) (consN (at2 f b cfg) Z) := by rw [cons,cons,nil]

#print axioms cons
end Aperture.PRA.StockModelPackedMap

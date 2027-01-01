import ArchiveArithmeticConservation
import ModeAcaGraphDischarge

/-! Exact original graph-law first-order sequent, obtained from the
actual admitted WO preprocessor derivation, using the checked
arithmetic endsequent conservation theorem. -/
set_option autoImplicit false
namespace Subclock.FiniteType.Extract.PAFirstOrder
open Subclock.Deduction Subclock.Deduction.Aca
open Subclock.Deduction.Aca.Model
open L2Logic.L2
open Aperture.Bridge (PR)

def gFor (p:PR 2):GraphPlan (graphPlan p).out p:=(graphPlan p).plan
def normCtx (p:PR 2):Context 0 2:=
  neg (graphTotal 0)::neg (graphUnique 0)::GraphLaw.context (gFor p).laws 1
theorem normSigns (p:PR 2):∀ a∈normCtx p,a.1=false:=by
  intro a h
  unfold normCtx at h
  simp only [List.mem_cons] at h
  rcases h with rfl|rfl|h
  · rfl
  · rfl
  · unfold GraphLaw.context at h
    obtain ⟨b,_,rfl⟩:=List.mem_map.mp h
    rfl
theorem normFlat (p:PR 2):(normCtx p).flat:=
  Context.flatCons (a:=neg (graphTotal (0 : Fin 2))) rfl
    (Context.flatCons (a:=neg (graphUnique (0 : Fin 2))) rfl (GraphLaw.flatContext (gFor p).laws _))
def ant (p:PR 2):List (Formula 0 2):=(normCtx p).map Prod.snd
def goal (p:PR 2):Formula 0 2:=failure 0 (tagCmp (gFor p).tag 1)
def namedAnt (p:PR 2):List Form:=namedCtx (normCtx p)
def namedGoal (p:PR 2):Form:=print0 (goal p)

theorem antFlat (p:PR 2)(a:Formula 0 2)(h:a∈ant p):a.degree=0:=by
  obtain ⟨v,hv,rfl⟩:=List.mem_map.mp h
  exact normFlat p v hv
theorem goalFlat (p:PR 2):(goal p).degree=0:=rfl

theorem actualNamedProof (p:PR 2)(d:Deriv arithmeticLeaves [] (WOSource.sentence p)):
    L2Logic.ACA0.FirstOrder.Derives (fun _=>False)
      (L2Logic.ACA0.FirstOrder.close (fun _=>False) (namedAnt p) (namedGoal p)) :=
  arithmeticConservation (normCtx p) (goal p) (normSigns p) (normFlat p)
    (goalFlat p) ((gFor p).reduceWO d 0 1)

theorem namedAntMap (p:PR 2):namedAnt p=(ant p).map print0:=by
  simp [namedAnt,namedCtx,ant,List.map_map,Function.comp_def]
#print axioms actualNamedProof
end Subclock.FiniteType.Extract.PAFirstOrder

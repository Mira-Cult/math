import FiniteOrderAnalysis.Internal.ApertureDiagramExact
import FiniteOrderAnalysis.Internal.ApertureDiagramGraph

/-! Literal represented nonacceptance of a numerical proof predicate,
independent of any operational clock. -/
namespace StockProvability.Representation
open Z3Source Z3Source.Diagram
open Aperture.Bridge Aperture.Formula Aperture.Names
noncomputable section
def noAccept (q : PR 1) : Fm :=
  .all .nat (.neg (represent q (terms (.var 0) Fin.elim0) (.succ .zero)))

theorem noAcceptWf {k : Nat} (hk : 2≤k) (q : PR 1) :
    (noAccept q).wf (Ctx.empty k) = true := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hk
  rw [Nat.add_comm]
  have h : Plane (noAccept q) := Plane.every (show Plane (.neg (represent q (terms (.var 0) Fin.elim0) (.succ .zero))) from
    fun n r t => Plane.represented q _ _ n r t)
  refine (h 0 0 (List.replicate j 0)).trans ?_
  apply allN
  change FormOK 1 0 (.neg (represent q (terms (.var 0) Fin.elim0) (.succ .zero)))
  simp only [FormOK]
  apply representOK
  · intro i; cases i using Fin.cases with
    | zero => exact varOK (by decide)
    | succ i => exact Fin.elim0 i
  · rfl

theorem noAcceptSays {k : Nat} (M : Henkin k) (hk : 2≤k) (q : PR 1) :
    M.truth (noAccept q) ↔ ∀ b : NumTm, ¬Graph M q (terms b Fin.elim0) (.succ .zero) := by
  unfold noAccept
  have d : SortTy.nat.level < k := by simp [SortTy.level]; omega
  apply Says.everyN
  · intro b _
    change M.truth (.neg (fill 0 b (represent q (terms (.var 0) Fin.elim0) (.succ .zero)))) ↔ _
    rw [fillRep,termsMap]
    have e1 : Aperture.Names.slot 0 b (.var 0)=b := by simp [Aperture.Names.slot,NumTm.subst]
    have e2 : Aperture.Names.slot 0 b (.succ .zero)=.succ .zero := rfl
    rw [e1,e2]
    have e : (fun i : Fin 0 => Aperture.Names.slot 0 b (Fin.elim0 i))=Fin.elim0 :=
      funext (fun i => Fin.elim0 i)
    rw [e]
    exact Says.neg (Says.same _) (Shape.ready (x:=.neg _) (graphShape hk _ _ _))
  · exact Shape.ready ⟨d,graphShape hk _ _ _⟩

end
end StockProvability.Representation

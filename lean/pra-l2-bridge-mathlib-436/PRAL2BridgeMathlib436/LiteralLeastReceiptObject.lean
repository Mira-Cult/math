import PRAL2BridgeMathlib436.LiteralArithmeticAbsolute
import PRALogic.ModelAutomation.LeastSelection
import L2Logic.RelationExistential

/-! Canonical least-acceptance certificates follow from arbitrary
acceptance certificates by the actual bounded selector. The conclusion
is the original arithmetic formula of the literal receipt checker. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 500000
namespace L2Logic.CodedOmega.Literal.L2Transfer
open L2Logic.L2 L2Logic.ACA0.Context L2Logic.Arithmetized PALogic.Spec.PA PALogic.PAControls PALogic.PRRepresentation Aperture.Bridge Aperture.Code LogicCommon.Hilbert
open Aperture.PRA Aperture.PRA.Packed Aperture.PRA.Packed.Rows
open scoped Aperture.PRA.Packed
open ModelArithmetic
variable {T : L2.Form→Prop} {Γ : List L2.Form}

theorem leastReceiptExists (p:PR 2) (x:Term)
    (success:D T Γ ((Relation.ex (.check p)).compile (fun _=>x))) :
    D T Γ ((Relation.ex (.check (leastAccept p))).compile (fun _=>x)) := by
  let ts : Fin 1→Term:=fun _=>x
  let goal:=(Relation.ex (.check (leastAccept p))).compile ts
  apply Relation.existsCompileElimFresh (.check p) ts goal success []
  intro w _ _ _ _
  let args : Fin 2→Term:=Fin.cases (.var w) ts
  let Δ:=Γ++[(Relation.check p).compile args]
  have ok:D T Δ (graph p args (.num 1)):=by
    change D T Δ ((Relation.check p).compile args)
    exact hyp (List.mem_append_right _ (List.mem_singleton_self _))
  apply withGraphValue (selectWithin p) args goal []
  intro v _ dv
  let Θ:=Δ++[graph (selectWithin p) args (.var v)]
  have E:∀ q∈Δ,q∈Θ:=fun q h=>List.mem_append_left _ h
  let g:=two (leastAccept p) (selectWithin p) (.proj 1)
  have checked:D T Θ (graph g args (.num 1)):=by
    apply graphFromModelPredicateImp p g ?_ args (weaken ok E)
    intro M _ _ xs h
    unfold g
    rw [twoE,Equations.proj]
    have ve:push (xs 0) (push (xs 1) Fin.elim0)=xs:=by
      funext i
      exact Fin.cases rfl (fun j=>Fin.cases rfl (fun k=>Fin.elim0 k) j) i
    have hh:at2 p (xs 0) (xs 1)=O:=by unfold at2;rw [ve];exact h
    have r:=selectWithinModel p (xs 0) (xs 1) hh
    unfold at2 at r
    rwa [ve] at r
  let gs : Fin 2→PR 2:=Fin.cases (selectWithin p) (fun _=>.proj 1)
  let zs : Fin 2→Term:=Fin.cases (.var v) ts
  have ds:∀ i,D T Θ (graph (gs i) args (zs i)):=by
    intro i
    refine Fin.cases (motive:=fun i=>D T Θ (graph (gs i) args (zs i))) dv
      (fun j=>Fin.cases (eqRefl x) (fun z=>Fin.elim0 z) j) i
  have receipt:D T Θ (graph (leastAccept p) zs (.num 1)):=
    (graphCompValues (leastAccept p) gs args zs (.num 1) ds).mp checked
  exact Relation.existsCompileIntro (.check (leastAccept p)) ts (.var v) receipt

#print axioms leastReceiptExists
end L2Logic.CodedOmega.Literal.L2Transfer

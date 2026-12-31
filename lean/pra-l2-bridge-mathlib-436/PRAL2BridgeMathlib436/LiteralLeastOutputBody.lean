import PRAL2BridgeMathlib436.LiteralLeastReceiptObject

/-! The canonical search receipt followed by an actual primitive-recursive
readout is an arithmetically total graph in the object calculus. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 400000
namespace L2Logic.CodedOmega.Literal.L2Transfer
open L2Logic.L2 L2Logic.ACA0.Context L2Logic.Arithmetized PALogic.Spec.PA PALogic.PAControls PALogic.PRRepresentation Aperture.Bridge Aperture.Code LogicCommon.Hilbert
variable {T : L2.Form→Prop} {Γ : List L2.Form}

/-- Arguments: output, canonical receipt, input. -/
def leastOutputBody (p output:PR 2) : Relation 3 :=
  .and (.check (two (leastAccept p) (.proj 1) (.proj 2)))
    (relEq (two output (.proj 2) (.proj 1)) (.proj 0))

theorem leastOutputTotal (p output:PR 2) (x:Term)
    (least:D T Γ ((Relation.ex (.check (leastAccept p))).compile (fun _=>x))) :
    D T Γ ((Relation.ex (Relation.ex (leastOutputBody p output))).compile (fun _=>x)) := by
  let ts:Fin 1→Term:=fun _=>x
  let goal:=(Relation.ex (Relation.ex (leastOutputBody p output))).compile ts
  apply Relation.existsCompileElimFresh (.check (leastAccept p)) ts goal least []
  intro w _ _ _ _
  let ws : Fin 2→Term:=Fin.cases (.var w) ts
  let us:=terms2 x (.var w)
  let Δ:=Γ++[(Relation.check (leastAccept p)).compile ws]
  have old:D T Δ (graph (leastAccept p) ws (.num 1)):=by
    change D T Δ ((Relation.check (leastAccept p)).compile ws)
    exact hyp (List.mem_append_right _ (List.mem_singleton_self _))
  apply withGraphValue output us goal []
  intro y _ dy
  let Θ:=Δ++[graph output us (.var y)]
  have E:∀ q∈Δ,q∈Θ:=fun q h=>List.mem_append_left _ h
  let vs : Fin 3→Term:=Fin.cases (.var y) ws
  let gs:Fin 2→PR 3:=Fin.cases (.proj 1) (fun _=>.proj 2)
  have ds:∀ i,D T Θ (graph (gs i) vs (ws i)):=by
    intro i
    refine Fin.cases (motive:=fun i=>D T Θ (graph (gs i) vs (ws i))) (eqRefl (.var w))
      (fun j=>Fin.cases (eqRefl x) (fun z=>Fin.elim0 z) j) i
  have good:D T Θ (graph (two (leastAccept p) (.proj 1) (.proj 2)) vs (.num 1)):=
    (graphCompValues (leastAccept p) gs vs ws (.num 1) ds).mpr (weaken old E)
  let os:Fin 2→PR 3:=Fin.cases (.proj 2) (fun _=>.proj 1)
  have dso:∀ i,D T Θ (graph (os i) vs (us i)):=by
    intro i
    refine Fin.cases (motive:=fun i=>D T Θ (graph (os i) vs (us i))) (eqRefl x)
      (fun j=>Fin.cases (eqRefl (.var w)) (fun z=>Fin.elim0 z) j) i
  have out:D T Θ (graph (two output (.proj 2) (.proj 1)) vs (.var y)):=
    (graphCompValues output os vs us (.var y) dso).mpr dy
  have result:D T Θ ((relEq (two output (.proj 2) (.proj 1)) (.proj 0)).compile vs):=
    (eqFlagRead (two output (.proj 2) (.proj 1)) (.proj 0) vs (.var y) (.var y) out (eqRefl _)).mpr (eqRefl _)
  have both:D T Θ ((leastOutputBody p output).compile vs):=by
    change D T Θ (.and (graph (two (leastAccept p) (.proj 1) (.proj 2)) vs (.num 1))
      ((relEq (two output (.proj 2) (.proj 1)) (.proj 0)).compile vs))
    exact (under T Θ).and_intro good result
  exact Relation.existsCompileIntro (Relation.ex (leastOutputBody p output)) ts (.var w)
    (Relation.existsCompileIntro (leastOutputBody p output) ws (.var y) both)

#print axioms leastOutputTotal
end L2Logic.CodedOmega.Literal.L2Transfer


import OrdinalAnalysisAdaptersPAClockReflection436.DirectBoundedLaws
import OrdinalAnalysisAdaptersPASchematic436.GraphRuleCertificates
import PRAL2BridgeMathlib436.LiteralComparisonReadback

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 60000000
set_option maxRecDepth 20000
set_option linter.style.haveILetI false
set_option linter.unusedSimpArgs false
pa_replay L2Logic.CodedOmega.Literal.L2Transfer.ltFlagRead

namespace PALogic.Spec.PA.NumericSyntax.SigmaReceipt.Model
open Aperture.PRA Aperture.PRA.Packed Aperture.Code Aperture.Bridge
open L2Logic.DirectGraph
open L2Logic.L2
open PAProofReplay.L2Logic.ACA0.ArithmeticHenkin
open L2Logic.PAOnly
open scoped Aperture.PRA.Packed
private abbrev a:PALogic.Spec.PA.Term:=.var 0
private abbrev b:PALogic.Spec.PA.Term:=.var 1
def atomNative (l neg:Bool)(a b:PALogic.Spec.PA.Term):PALogic.Spec.PA.Form :=
  let p:=if l then .lt a b else .eq a b
  if neg then .neg p else p
def atomGraphBody (l neg:Bool):PALogic.Spec.PA.Form :=
  erase (compile (atomTruthG (n:=2) l neg (.var 0) (.var 1)) (fun i=>.var i.val))
def atomGraphBridgeBody (l neg:Bool):PALogic.Spec.PA.Form :=
  .imp (atomNative l neg a b) (atomGraphBody l neg)

private theorem nativeLtHas {T:L2Logic.L2.Form→Prop}(Dg:LogicalDiagram T)(x y:PALogic.Spec.PA.Term):
    Dg.Has (.lt x y) ↔ (letI : Aperture.PRA.Ops (Number Dg):=numberOps Dg;mkNumber Dg x<ₚmkNumber Dg y) := by
  letI : Aperture.PRA.Ops (Number Dg):=numberOps Dg
  letI : Aperture.PRA.Model (Number Dg):=numberModel Dg
  let ts:Fin 2→PALogic.Spec.PA.Term:=Fin.cases x (Fin.cases y Fin.elim0)
  let P:=L2Logic.ACA0.Context.graph (L2Logic.CodedOmega.Literal.L2Transfer.ltFlag (.proj 0) (.proj 1)) ts (.num 1)
  have h:Dg.Has P ↔ mkNumber Dg x<ₚmkNumber Dg y:=by
    rw [←evalGraphHas Dg]
    have eq:(fun i=>mkNumber Dg (ts i))=push (mkNumber Dg x) (push (mkNumber Dg y) Fin.elim0):=by
      funext i;refine Fin.cases rfl (fun j=>Fin.cases rfl (fun z=>z.elim0) j) i
    rw [eq]
    change at2 _ _ _=mkNumber Dg (.succ .zero) ↔ _
    rw [←succValue,←ZValue]
    have ee:=L2Logic.CodedOmega.Literal.L2Transfer.ltFlagIff (.proj 0) (.proj 1) (push (mkNumber Dg x) (push (mkNumber Dg y) Fin.elim0))
    rw [Equations.proj,Equations.proj] at ee
    exact ee
  have hread : Dg.Has (.lt x y) ↔ Dg.Has P := by
    constructor
    · intro hx
      apply Dg.apply (Γ:=[.lt x y]) ?_ (by intro q hq;rw [List.mem_singleton.mp hq];exact hx)
      exact (PAProofReplay.L2Logic.CodedOmega.Literal.L2Transfer.ltFlagRead (.proj 0) (.proj 1) ts x y
        (PAProofReplay.L2Logic.ACA0.Context.eqRefl _) (PAProofReplay.L2Logic.ACA0.Context.eqRefl _)).mpr
        (PAProofReplay.L2Logic.ACA0.Context.hyp (by simp))
    · intro hp
      apply Dg.apply (Γ:=[P]) ?_ (by intro q hq;rw [List.mem_singleton.mp hq];exact hp)
      exact (PAProofReplay.L2Logic.CodedOmega.Literal.L2Transfer.ltFlagRead (.proj 0) (.proj 1) ts x y
        (PAProofReplay.L2Logic.ACA0.Context.eqRefl _) (PAProofReplay.L2Logic.ACA0.Context.eqRefl _)).mp
        (PAProofReplay.L2Logic.ACA0.Context.hyp (by simp [P]))
  exact hread.trans h
theorem atomGraphBridgeBodyDerives (l neg:Bool):Derives (atomGraphBridgeBody l neg) := by
  rw [←eraseOfPA (atomGraphBridgeBody l neg)]
  apply diagramComplete
  intro s
  let Dg:=s.diagram
  letI : Aperture.PRA.Ops (Number Dg):=numberOps Dg
  letI : Aperture.PRA.Model (Number Dg):=numberModel Dg
  let ts:Fin 2→PALogic.Spec.PA.Term:=fun i=>.var i.val
  let x:=mkNumber Dg a
  let y:=mkNumber Dg b
  have hgraph:Dg.Has (compile (atomTruthG (n:=2) l neg (.var 0) (.var 1)) ts) ↔ atomTruth l neg x y := by
    rw [directGraphTruth Dg (ZValue Dg).symm (fun t=>(succValue Dg t).symm),atomTruthGExact]
    rfl
  change Dg.Has (ofPA (atomGraphBridgeBody l neg))
  rw [atomGraphBridgeBody,ofPA,Dg.imp]
  intro h
  rw [atomGraphBody,eraseExact]
  apply hgraph.mpr
  cases l <;> cases neg <;> simp only [atomNative,ofPA,atomTruth,Bool.false_eq_true,Bool.true_eq_false,ite_true,ite_false] at h ⊢
  · exact (numberEqual Dg a b).mpr h
  · have ne:x≠y:=fun e=>(Dg.neg _).mp h ((numberEqual Dg a b).mp e)
    rcases leOrLt x y with yes|no
    · rcases ltOrEq yes with lt|eq
      · exact .inl lt
      · exact False.elim (ne eq)
    · exact .inr no
  · exact (nativeLtHas Dg a b).mp h
  · have ne:¬x<ₚy:=fun e=>(Dg.neg _).mp h ((nativeLtHas Dg a b).mpr e)
    rcases leOrLt y x with yes|no
    · exact leSucc yes
    · exact False.elim (ne no)
def atomGraphBridgeLaw (l neg:Bool):PALogic.Spec.PA.Form :=
  PALogic.PRRepresentation.graphClose 2 (atomGraphBridgeBody l neg)
theorem atomGraphBridgeDerives (l neg:Bool):Derives (atomGraphBridgeLaw l neg) :=
  PALogic.PRRepresentation.graphCloseDerives _ _ (atomGraphBridgeBodyDerives l neg)
/-- The other direction for the positive strict-comparison graph, needed
when the direct bounded-universal law's premise is instantiated. -/
def ltGraphBackBody:PALogic.Spec.PA.Form:=
  .imp (atomGraphBody true false) (atomNative true false a b)
def ltGraphBackLaw:PALogic.Spec.PA.Form:=
  PALogic.PRRepresentation.graphClose 2 ltGraphBackBody
theorem ltGraphBackBodyDerives:Derives ltGraphBackBody:=by
  rw [←eraseOfPA ltGraphBackBody]
  apply diagramComplete
  intro s
  let Dg:=s.diagram
  letI : Aperture.PRA.Ops (Number Dg):=numberOps Dg
  letI : Aperture.PRA.Model (Number Dg):=numberModel Dg
  change Dg.Has (ofPA ltGraphBackBody)
  rw [ltGraphBackBody,ofPA,Dg.imp]
  intro h
  rw [atomGraphBody,eraseExact,directGraphTruth Dg (ZValue Dg).symm (fun t=>(succValue Dg t).symm),atomTruthGExact] at h
  exact (nativeLtHas Dg a b).mpr h
theorem ltGraphBackDerives:Derives ltGraphBackLaw:=
  PALogic.PRRepresentation.graphCloseDerives _ _ ltGraphBackBodyDerives
#print axioms ltGraphBackDerives
#print axioms atomGraphBridgeDerives
end PALogic.Spec.PA.NumericSyntax.SigmaReceipt.Model

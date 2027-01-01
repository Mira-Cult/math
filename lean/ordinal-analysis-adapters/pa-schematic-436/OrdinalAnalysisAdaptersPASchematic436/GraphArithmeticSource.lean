import OrdinalAnalysisAdaptersPASchematic436.GraphRuleCertificates
import L2Logic.PRGraphMultiplication
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 30000000
set_option maxRecDepth 20000
pa_replay L2Logic.ACA0.Context.graphPlus
pa_replay L2Logic.ACA0.Context.graphMulForward
pa_replay L2Logic.ACA0.Context.eqRefl
namespace PALogic.PRRepresentation
open PALogic.Spec.PA Aperture.Bridge Aperture.Code L2Logic.PAOnly L2Logic.L2
open PALogic.Spec.PA.NumericSyntax (mulPR)
open PAProofReplay.L2Logic.ACA0.Context

def arithmeticGraphPR (mul:Bool):PR 2 := if mul then mulPR else add (.proj 0) (.proj 1)
def arithmeticGraphBody (mul:Bool):PALogic.Spec.PA.Form :=
  let a:Term:=.var 0
  let b:Term:=.var 1
  compile (arithmeticGraphPR mul) (Fin.cases a (Fin.cases b Fin.elim0))
    (if mul then .mul a b else .add a b)
def arithmeticGraphLaw (mul:Bool):PALogic.Spec.PA.Form := graphClose 2 (arithmeticGraphBody mul)
theorem arithmeticGraphBodyDerives (mul:Bool):PALogic.Spec.PA.Derives (arithmeticGraphBody mul) := by
  let a:Term:=.var 0
  let b:Term:=.var 1
  let ts:Fin 2→Term:=Fin.cases a (Fin.cases b Fin.elim0)
  let p:=ofPA (arithmeticGraphBody mul)
  have h:D (fun _=>False) [] p := by
    cases mul
    · let us:Fin 2→Term:=Fin.cases b (Fin.cases a Fin.elim0)
      let gs:Fin 2→PR 2:=Fin.cases (.proj 1) (fun _=>.proj 0)
      change D (fun _=>False) [] (L2Logic.ACA0.Context.graph (.comp plus gs) ts (.add a b))
      apply PAProofReplay.L2Logic.ACA0.Context.graphCompIntro plus gs ts us (.add a b)
      · intro i
        refine Fin.cases ?_ (fun j=>Fin.cases ?_ (fun z=>z.elim0) j) i
        · exact PAProofReplay.L2Logic.ACA0.Context.eqRefl b
        · exact PAProofReplay.L2Logic.ACA0.Context.eqRefl a
      · exact PAProofReplay.L2Logic.ACA0.Context.graphPlus a b
    · exact PAProofReplay.L2Logic.ACA0.Context.graphMulForward a b
  have e:=h (fun _ h=>False.elim h)
  change PALogic.Spec.PA.Derives (erase p) at e
  simpa only [p,eraseOfPA] using e
theorem arithmeticGraphLawDerives (mul:Bool):PALogic.Spec.PA.Derives (arithmeticGraphLaw mul):=
  graphCloseDerives _ _ (arithmeticGraphBodyDerives mul)
#print axioms arithmeticGraphLawDerives
end PALogic.PRRepresentation

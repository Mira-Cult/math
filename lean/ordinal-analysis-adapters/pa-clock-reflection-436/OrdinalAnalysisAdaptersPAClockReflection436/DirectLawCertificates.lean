import OrdinalAnalysisAdaptersPAClockReflection436.DirectGraphTruth
import OrdinalAnalysisAdaptersPAClockReflection436.DirectGraphWitness
import OrdinalAnalysisAdaptersPASchematic436.GraphLawScope
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 12000000
set_option linter.unusedSimpArgs false
namespace L2Logic.DirectGraph
open Aperture.PRA Aperture.Bridge Aperture.Graded.ArrowFloor.Model
open L2Logic.L2 PALogic.Spec.PA PALogic.PRRepresentation
open L2Logic.PredicateMacro (Arg)
open PAProofReplay.L2Logic.ACA0.ArithmeticHenkin
/-- Close a law in the standard positional parameter order, while using
the same original graph/mixed source formula, so the numerical template
specializer can consume the actual source certificate. -/
def positionalBody {n:Nat}(r:GraphMacro n):PALogic.Spec.PA.Form:=
  L2Logic.PAOnly.erase (compile r (fun i=>.var i.val))
def positionalLaw {n:Nat}(r:GraphMacro n):PALogic.Spec.PA.Form:=
  graphClose n (positionalBody r)

theorem positionalLawDerives {n:Nat}(r:GraphMacro n)
    (h:∀ (M:Type) [Ops M] [Model M] (B:Nat→M→Prop),
      FullInduction B→∀ v:Fin n→M,holds r v):
    PALogic.Spec.PA.Derives (positionalLaw r) := by
  apply graphCloseDerives
  apply L2Logic.PAOnly.diagramComplete
  intro s
  let Dg:=s.diagram
  letI : Ops (Number Dg):=numberOps Dg
  letI : Model (Number Dg):=numberModel Dg
  have hz:=(ZValue Dg).symm
  have hs:=fun t=>(succValue Dg t).symm
  apply (directGraphTruth Dg hz hs r (fun i=>.var i.val)).mpr
  exact h _ (predicateAssignment Dg) (fullInduction Dg hz hs) _

theorem positionalFromClosed {n:Nat}(r:GraphMacro n)
    (h:∀ (M:Type) [Ops M] [Model M] (B:Nat→M→Prop),FullInduction B→holds (M:=M) (closeG n r) Fin.elim0):
    PALogic.Spec.PA.Derives (positionalLaw r) := by
  apply positionalLawDerives
  intro M _ _ B ind v
  exact (closeHolds n r).mp (h M B ind) v

theorem argScope {n:Nat}(a:Arg n)(ts:Fin n→Term)(x:Nat)
    (h:x∈(a.term ts).vars):∃ i,x∈(ts i).vars := by
  induction a with
  | var i=>exact ⟨i,h⟩
  | zero=>simp [Arg.term,Term.vars] at h
  | succ a ih=>apply ih;exact h

theorem graphMacroScope {n:Nat}(r:GraphMacro n)(ts:Fin n→Term)(x:Nat)
    (h:x∈(compile r ts).freeNumVars):∃ i,x∈(ts i).vars := by
  induction r with
  | graph p args out=>
    simp only [compile,L2Logic.ACA0.Context.graph,L2Logic.ofPA_freeNumVars] at h
    rcases compile_scope p _ _ x h with he|⟨i,he⟩
    · exact argScope out ts x he
    · exact argScope (args i) ts x he
  | imp p q ih jh=>
    simp only [compile,L2Logic.L2.Form.freeNumVars,List.mem_append] at h
    exact h.elim (ih ts) (jh ts)
  | neg p ih=>
    exact ih ts h
  | all p ih =>
    simp only [compile,L2Logic.L2.Form.freeNumVars,List.mem_filter] at h
    obtain ⟨h,hne⟩:=h
    obtain ⟨i,hi⟩:=ih _ h
    revert hi
    refine Fin.cases ?_ (fun j=>?_) i
    · intro hi
      simp [Fin.cases_zero,Term.vars] at hi
      simp [hi] at hne
    · intro hi
      exact ⟨j,hi⟩

theorem positionalLawClosed {n:Nat}(r:GraphMacro n):
    (ofPA (positionalLaw r)).freeNumVars=[] := by
  unfold positionalLaw
  apply finiteCloseClosed
  unfold positionalBody
  intro x h
  have q:=graphMacroScope r (fun i=>.var i.val) x (by rw [←eraseExact r,ofPA_freeNumVars];exact h)
  obtain ⟨i,hi⟩:=q
  simp [Term.vars] at hi
  rw [hi]
  exact i.isLt
#print axioms positionalFromClosed
#print axioms positionalLawClosed
end L2Logic.DirectGraph

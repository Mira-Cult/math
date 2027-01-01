import OrdinalAnalysisAdaptersPAClockReflection436.DirectGraphSyntax
import OrdinalAnalysisAdaptersPAClockReflection436.PredicateMacroTruth
import PAHenkinReplay436.PAFullInduction

/-! Exact direct graph truth in the original PA Henkin replay. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 20000000
set_option maxRecDepth 10000

namespace L2Logic.DirectGraph
open Aperture.PRA Aperture.Bridge
open L2Logic.PredicateMacro (Arg)
variable {M:Type} [Ops M]
def holds : {n:Nat}→GraphMacro n→(Fin n→M)→Prop
  | _,.graph p args out,xs=>Aperture.PRA.eval p (fun i=>(args i).val xs)=out.val xs
  | _,.imp p q,xs=>holds p xs→holds q xs
  | _,.neg p,xs=>¬holds p xs
  | _,.all p,xs=>∀ a,holds p (Fin.cases a xs)
end L2Logic.DirectGraph

namespace L2Logic.ACA0.ArithmeticHenkin
open L2Logic.L2 PALogic.PRRepresentation PALogic.PAControls
open PALogic.Spec.PA (Term Term.num)
open L2Logic.ACA0.Context
open L2Logic.DirectGraph
variable {T:L2Logic.L2.Form→Prop}(Dg:LogicalDiagram T)
theorem allDirectGraphHas {n:Nat}(r:GraphMacro (n+1))(ts:Fin n→Term):
    Dg.Has (compile (.all r) ts)↔∀ t:Term,Dg.Has (compile r (Fin.cases t ts)):=by
  constructor
  · intro h t
    exact Dg.apply (allCompileElim r ts t (Γ:=[compile (.all r) ts]) (hyp (by simp)))
      (by intro p hp;have eq:p=compile (.all r) ts:=List.mem_singleton.mp hp;rw [eq];exact h)
  · intro h
    apply Classical.byContradiction
    intro e
    let x:=bound ts .zero
    let vs:Fin (n+1)→Term:=Fin.cases (.var x) ts
    let P:=compile r vs
    obtain ⟨y,xy,hy,hb,nq⟩:=Dg.counter (x:=x) (p:=P) e
    have subst:(fun i=>(vs i).subst x (.var y))=Fin.cases (.var y) ts:=by
      funext i
      refine Fin.cases ?_ (fun j=>?_) i
      · simp [vs,Term.subst]
      · exact term_subst_of_not_mem _ _ _ (fun q=>Nat.lt_irrefl _ (boundArg ts .zero j x q))
    apply nq
    apply (Dg.iffDerivation (p:=P.subst0 x (.var y)) (q:=compile r (Fin.cases (.var y) ts)) (fun Γ=>?_)).mpr
      (h (.var y))
    rw [← subst]
    exact compileSubstDerives r vs x (.var y) (safeVarOfNoBind _ _ _ hb)

theorem directGraphTruth
    (zero : letI := numberOps Dg; mkNumber Dg .zero=(Aperture.PRA.Z:Number Dg))
    (succ : letI := numberOps Dg; ∀ t:Term,mkNumber Dg (.succ t)=Aperture.PRA.S (mkNumber Dg t))
    {n : Nat} (r : GraphMacro n) (ts : Fin n→Term) :
    letI:=numberOps Dg
    Dg.Has (compile r ts) ↔ holds r (fun i=>mkNumber Dg (ts i)) := by
  letI:=numberOps Dg
  induction r with
  | graph p args out=>
    unfold L2Logic.DirectGraph.compile holds
    rw [←evalGraphHas Dg]
    have eq : (fun i=>(args i).val (fun j=>mkNumber Dg (ts j)))=(fun i=>mkNumber Dg ((args i).term ts)) := by
      funext i;exact argValue Dg zero succ _ _
    rw [eq,argValue Dg zero succ]
  | imp p q ih jh=>
    exact (Dg.imp).trans (imp_congr (ih ts) (jh ts))
  | neg p ih=>exact (Dg.neg _).trans (not_congr (ih ts))
  | all p ih=>
    rw [allDirectGraphHas Dg]
    constructor
    · intro h a
      let t:=representative Dg a
      have v:=ih (Fin.cases t ts)
      have eq:(fun i=>mkNumber Dg (Fin.cases t ts i))=Fin.cases a (fun i=>mkNumber Dg (ts i)):=by
        funext i;exact Fin.cases (representativeExact Dg a) (fun _=>rfl) i
      rw [eq] at v
      exact v.mp (h t)
    · intro h t
      have eq:(fun i=>mkNumber Dg (Fin.cases t ts i))=Fin.cases (mkNumber Dg t) (fun i=>mkNumber Dg (ts i)):=by funext i;exact Fin.cases rfl (fun _=>rfl) i
      apply (ih (Fin.cases t ts)).mpr
      rw [eq];exact h (mkNumber Dg t)

end L2Logic.ACA0.ArithmeticHenkin

pa_replay L2Logic.ACA0.ArithmeticHenkin.directGraphTruth

namespace L2Logic.DirectGraph
open Aperture.PRA Aperture.Graded.ArrowFloor.Model PAProofReplay.L2Logic.ACA0.ArithmeticHenkin
/-- A semantic proof in every actual full arithmetic-induction model
gives a finite source PA theorem of the original direct PR graphs. -/
theorem closedGraphDerives (r:GraphMacro 0)
    (h:∀ (M:Type) [Ops M] [Model M] (B:Nat→M→Prop),FullInduction B→holds (M:=M) r Fin.elim0):
    PALogic.Spec.PA.Derives (L2Logic.PAOnly.erase (compile r Fin.elim0)) := by
  apply L2Logic.PAOnly.diagramComplete
  intro s
  let Dg:=s.diagram
  letI : Ops (Number Dg):=numberOps Dg
  letI : Model (Number Dg):=numberModel Dg
  have hz:=(ZValue Dg).symm
  have hs:=fun t=>(succValue Dg t).symm
  apply (directGraphTruth Dg hz hs r Fin.elim0).mpr
  have vv:(fun i:Fin 0=>mkNumber Dg (Fin.elim0 i))=Fin.elim0:=by funext i;exact i.elim0
  rw [vv]
  exact h _ (predicateAssignment Dg) (fullInduction Dg hz hs)

#print axioms closedGraphDerives
end L2Logic.DirectGraph

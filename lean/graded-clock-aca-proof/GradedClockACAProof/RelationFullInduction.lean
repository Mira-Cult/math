import GradedClockACAProof.RelationTruth
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 6000000
namespace L2Logic.ACA0.ArithmeticHenkin
open L2Logic.L2 PALogic.PRRepresentation PALogic.PAControls
open PALogic.Spec.PA (Term Term.num)
open L2Logic.ACA0.Context
open L2Logic.Arithmetized L2Logic.Arithmetized.Relation
open Aperture.Bridge
open Aperture.Graded.ArrowFloor.Candidate
open Aperture.Graded.ArrowFloor.Model
variable {T:Form→Prop}(Dg:LogicalDiagram T)

theorem fullInduction
    (zero : letI := numberOps Dg; mkNumber Dg .zero=(Aperture.PRA.Z:Number Dg))
    (succ : letI := numberOps Dg; ∀ t:Term,mkNumber Dg (.succ t)=Aperture.PRA.S (mkNumber Dg t)) :
    letI := numberOps Dg
    FullInduction (predicateAssignment Dg):=by
  letI := numberOps Dg
  intro n r xs base step i
  let ts:Fin n→Term:=fun j=>representative Dg (xs j)
  have vals:(fun j=>mkNumber Dg (ts j))=xs:=funext (fun j=>representativeExact Dg (xs j))
  have vec (t:Term):(fun j=>mkNumber Dg (Fin.cases t ts j))=Fin.cases (mkNumber Dg t) xs:=by
    rw [←vals]
    funext j;exact Fin.cases rfl (fun _=>rfl) j
  have baseHas:Dg.Has (r.compile (Fin.cases .zero ts)):=by
    apply (relationTruth Dg zero succ r _).mpr
    rw [vec,zero];exact base
  have stepHas:Dg.Has (stepF r ts):=by
    apply Classical.byContradiction
    intro h
    let x:=bound ts .zero
    let args:Fin (n+1)→Term:=Fin.cases (.var x) ts
    let argsS:Fin (n+1)→Term:=Fin.cases (.succ (.var x)) ts
    let P:=r.compile args
    let Q:=r.compile argsS
    obtain ⟨y,_,_,hb,hn⟩:=Dg.counter (x:=x) (p:=.imp P Q) h
    have hp:y∉boundNums P:=fun m=>hb (List.mem_append_left _ m)
    have hq:y∉boundNums Q:=fun m=>hb (List.mem_append_right _ m)
    have param(j:Fin n):x∉(ts j).vars:=fun z=>Nat.lt_irrefl _ (boundArg ts .zero j x z)
    have sp:(fun j=>(args j).subst x (.var y))=Fin.cases (.var y) ts:=by
      funext j;refine Fin.cases ?_ (fun a=>?_) j
      · simp [args,Term.subst]
      · exact term_subst_of_not_mem _ _ _ (param a)
    have sq:(fun j=>(argsS j).subst x (.var y))=Fin.cases (.succ (.var y)) ts:=by
      funext j;refine Fin.cases ?_ (fun a=>?_) j
      · simp [argsS,Term.subst]
      · exact term_subst_of_not_mem _ _ _ (param a)
    have pe:Dg.Has (P.subst0 x (.var y))↔
        modelHolds (predicateAssignment Dg) r (Fin.cases (mkNumber Dg (.var y)) xs):=by
      apply Iff.trans (b:=Dg.Has (r.compile (Fin.cases (.var y) ts)))
      · apply Dg.iffDerivation
        intro Γ;rw [←sp]
        exact compileSubstDerives r args x (.var y) (safeVarOfNoBind _ _ _ hp)
      · rw [relationTruth Dg zero succ,vec]
    have qe:Dg.Has (Q.subst0 x (.var y))↔
        modelHolds (predicateAssignment Dg) r (Fin.cases (Aperture.PRA.S (mkNumber Dg (.var y))) xs):=by
      apply Iff.trans (b:=Dg.Has (r.compile (Fin.cases (.succ (.var y)) ts)))
      · apply Dg.iffDerivation
        intro Γ;rw [←sq]
        exact compileSubstDerives r argsS x (.var y) (safeVarOfNoBind _ _ _ hq)
      · rw [relationTruth Dg zero succ,vec,succ]
    apply hn
    change Dg.Has (.imp (P.subst0 x (.var y)) (Q.subst0 x (.var y)))
    exact Dg.imp.mpr (fun d=>qe.mpr (step _ (pe.mp d)))
  have allHas:=Dg.apply (compiledInductionAxiom (T:=T) r ts) (by
    intro a ha;simp at ha;rcases ha with rfl|rfl <;> assumption)
  have e: modelHolds (predicateAssignment Dg) (.all r) (fun j=>mkNumber Dg (ts j)):=
    (relationTruth Dg zero succ (.all r) ts).mp allHas
  rw [vals] at e
  exact e i
#print axioms fullInduction
end L2Logic.ACA0.ArithmeticHenkin

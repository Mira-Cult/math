import ArithmeticHenkin.CanonicalNumberQuotient
import ArithmeticHenkin.DiagramQuantifiers
import L2Logic.RelationMembership
import ArithmeticHenkin.RelationInductionAxiom
import GradedClockArithmetic.ArithInduction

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

noncomputable def predicateAssignment (X:Nat)(y:Number Dg):Prop:=
  Dg.Has (.mem (representative Dg y) X)

theorem memNumber (X:Nat)(t:Term):
    predicateAssignment Dg X (mkNumber Dg t)↔Dg.Has (.mem t X):=by
  unfold predicateAssignment
  let u:=representative Dg (mkNumber Dg t)
  have eq:Dg.Has (.eq u t):=(numberEqual Dg _ _).mp (representativeExact Dg _)
  have eq':Dg.Has (.eq t u):=(numberEqual Dg _ _).mp (representativeExact Dg _).symm
  constructor
  · intro h
    exact Dg.apply (memEq X (a:=u) (b:=t) (hyp (Γ:=[.eq u t,.mem u X]) (by simp)) (hyp (by simp)))
      (by intro a ha;simp at ha;rcases ha with rfl|rfl <;> assumption)
  · intro h
    exact Dg.apply (memEq X (a:=t) (b:=u) (hyp (Γ:=[.eq t u,.mem t X]) (by simp)) (hyp (by simp)))
      (by intro a ha;simp at ha;rcases ha with rfl|rfl <;> assumption)

theorem hasMemGraph {n:Nat}(p:PR n)(ts:Fin n→Term)(X:Nat)(u:Term)
    (g:Dg.Has (graph p ts u)): Dg.Has ((Relation.mem X p).compile ts)↔Dg.Has (.mem u X):=by
  let A:=(Relation.mem X p).compile ts
  let B:=Form.mem u X
  let G:=graph p ts u
  constructor
  · intro h
    exact Dg.apply ((memCompileValue p ts X u (Γ:=[G,A]) (hyp (by simp [G]))).mp (hyp (by simp [A])))
      (by intro a ha;simp at ha;rcases ha with rfl|rfl <;> assumption)
  · intro h
    exact Dg.apply ((memCompileValue p ts X u (Γ:=[G,B]) (hyp (by simp [G]))).mpr (hyp (by simp [B])))
      (by intro a ha;simp at ha;rcases ha with rfl|rfl <;> assumption)

theorem allCompileHas {n:Nat}(r:Relation (n+1))(ts:Fin n→Term):
    Dg.Has ((Relation.all r).compile ts)↔∀ t:Term,Dg.Has (r.compile (Fin.cases t ts)):=by
  constructor
  · intro h t
    exact Dg.apply (allCompileElim r ts t (Γ:=[(Relation.all r).compile ts]) (hyp (by simp)))
      (by intro p hp;have eq:p=(Relation.all r).compile ts:=List.mem_singleton.mp hp;rw [eq];exact h)
  · intro h
    apply Classical.byContradiction
    intro e
    let x:=bound ts .zero
    let vs:Fin (n+1)→Term:=Fin.cases (.var x) ts
    let P:=r.compile vs
    obtain ⟨y,xy,hy,hb,nq⟩:=Dg.counter (x:=x) (p:=P) e
    have subst:(fun i=>(vs i).subst x (.var y))=Fin.cases (.var y) ts:=by
      funext i
      refine Fin.cases ?_ (fun j=>?_) i
      · simp [vs,Term.subst]
      · exact term_subst_of_not_mem _ _ _ (fun q=>Nat.lt_irrefl _ (boundArg ts .zero j x q))
    apply nq
    apply (Dg.iffDerivation (p:=P.subst0 x (.var y)) (q:=r.compile (Fin.cases (.var y) ts)) (fun Γ=>?_)).mpr
      (h (.var y))
    rw [← subst]
    exact compileSubstDerives r vs x (.var y) (safeVarOfNoBind _ _ _ hb)

-- The two value/operation equations are supplied by the canonical graph
-- endpoint. They are not assumptions in the final instantiated result.
theorem relationTruth
    (zero : letI := numberOps Dg; mkNumber Dg .zero=(Aperture.PRA.Z:Number Dg))
    (succ : letI := numberOps Dg; ∀ t:Term,mkNumber Dg (.succ t)=Aperture.PRA.S (mkNumber Dg t))
    {n:Nat}(r:Relation n)(ts:Fin n→Term):
    letI := numberOps Dg
    Dg.Has (r.compile ts) ↔ modelHolds (predicateAssignment Dg) r (fun i=>mkNumber Dg (ts i)):=by
  letI := numberOps Dg
  induction r with
  | check p=>
    change Dg.Has (graph p ts (.num 1))↔Aperture.PRA.eval p (fun i=>mkNumber Dg (ts i))=Aperture.PRA.O
    rw [←evalGraphHas Dg]
    change _ = mkNumber Dg (.succ .zero) ↔ _
    rw [succ,zero];rfl
  | mem X p=>
    let v:=Aperture.PRA.eval p (fun i=>mkNumber Dg (ts i))
    let u:=representative Dg v
    have g:Dg.Has (graph p ts u):=(evalGraphHas Dg _ _ _).mp (representativeExact Dg _).symm
    rw [hasMemGraph Dg p ts X u g]
    rfl
  | imp p q ih jh=>
    change Dg.Has (.imp (p.compile ts) (q.compile ts)) ↔ _
    exact (Dg.imp).trans (imp_congr (ih ts) (jh ts))
  | neg p ih=>
    change Dg.Has (.neg (p.compile ts)) ↔ _
    exact (Dg.neg _).trans (not_congr (ih ts))
  | all p ih=>
    rw [allCompileHas Dg]
    constructor
    · intro h a
      let t:=representative Dg a
      have v:=ih (Fin.cases t ts)
      have eq:(fun i=>mkNumber Dg (Fin.cases t ts i))=Fin.cases a (fun i=>mkNumber Dg (ts i)):=by
        funext i
        refine Fin.cases (representativeExact Dg a) (fun j=>rfl) i
      rw [eq] at v
      exact v.mp (h t)
    · intro h t
      have eq:(fun i=>mkNumber Dg (Fin.cases t ts i))=Fin.cases (mkNumber Dg t) (fun i=>mkNumber Dg (ts i)):=by
        funext i;exact Fin.cases rfl (fun _=>rfl) i
      apply (ih (Fin.cases t ts)).mpr
      rw [eq];exact h (mkNumber Dg t)

#print axioms relationTruth
end L2Logic.ACA0.ArithmeticHenkin

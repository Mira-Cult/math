import ArithmeticHenkin.Saturation
import GradedClockACAProof.RelationFullInduction
import GradedClockArithmetic.ModelUpper
set_option autoImplicit false
set_option warningAsError true
namespace L2Logic.ACA0.ArithmeticHenkin
open L2Logic.L2 L2Logic.ACA0.Context
open L2Logic.Arithmetized
open Aperture.Graded.ArrowFloor.Model
open Aperture.Graded.ArrowFloor.Candidate
variable {T:Form→Prop}

/-- A genuine accepted source derivation from validity in every saturated
arithmetic term model. The extra predicate variables are interpreted by
the actual diagram; no standard-model truth assumption is introduced. -/
theorem extractRelation
    (zero : ∀ Dg:LogicalDiagram T, letI := numberOps Dg; mkNumber Dg .zero=(Aperture.PRA.Z:Number Dg))
    (succ : ∀ Dg:LogicalDiagram T, letI := numberOps Dg; ∀ t,mkNumber Dg (.succ t)=Aperture.PRA.S (mkNumber Dg t))
    (r:Relation 0)
    (truth : ∀ Dg:LogicalDiagram T, letI := numberOps Dg
      modelHolds (predicateAssignment Dg) r Fin.elim0):
    D T [] (r.compile Fin.elim0):=by
  apply Classical.byContradiction
  intro h
  let s:Seed T:=⟨[.neg (r.compile Fin.elim0)],fun bad=>h (fromDeny (Γ:=[]) bad)⟩
  let Dg:=s.diagram
  have ht:=truth Dg
  have hs:Dg.Has (.neg (r.compile Fin.elim0)):=s.hasHyp (n:=0) (by simp [s,Seed.stage])
  have eq:(fun i=>mkNumber Dg (Fin.elim0 i):Fin 0→Number Dg)=Fin.elim0:=by
    funext i;exact i.elim0
  have hp: Dg.Has (r.compile Fin.elim0):=by
    apply (relationTruth Dg (zero Dg) (succ Dg) r Fin.elim0).mpr
    rw [eq];exact ht
  exact Dg.clash hp hs

theorem literalLeastOfModel
    (model : ∀ Dg:LogicalDiagram T, @Aperture.PRA.Model (Number Dg) (numberOps Dg))
    (zero : ∀ Dg:LogicalDiagram T, letI := numberOps Dg; mkNumber Dg .zero=(Aperture.PRA.Z:Number Dg))
    (succ : ∀ Dg:LogicalDiagram T, letI := numberOps Dg; ∀ t,mkNumber Dg (.succ t)=Aperture.PRA.S (mkNumber Dg t))
    (d X:Nat):
    D T [] ((leastF d X).compile Fin.elim0):=by
  apply extractRelation zero succ
  intro Dg
  letI := numberOps Dg
  letI := model Dg
  exact modelLeastFormula (fullInduction Dg (zero Dg) (succ Dg)) d X
#print axioms literalLeastOfModel
end L2Logic.ACA0.ArithmeticHenkin

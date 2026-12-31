import GradedClockACAProof.ArrowFloorACA
import L2Logic.PRWellFoundedness
set_option autoImplicit false
set_option warningAsError true
namespace L2Logic.ACA0.ArithmeticHenkin
open L2Logic.L2 L2Logic.ACA0.Context L2Logic.ACA0.PRWellFoundedness
open L2Logic.Arithmetized L2Logic.Arithmetized.Relation
open Aperture.Bridge Aperture.PRA
open Aperture.Graded.ArrowFloor Aperture.Graded.ArrowFloor.Arithmetic
open Aperture.Graded.ArrowFloor.Candidate Aperture.Graded.ArrowFloor.Model

def complementAtoms {n:Nat}:Relation n→Relation n
  | .check p => .check p
  | .mem X p => .neg (.mem X p)
  | .imp p q => .imp (complementAtoms p) (complementAtoms q)
  | .neg p => .neg (complementAtoms p)
  | .all p => .all (complementAtoms p)

variable {M:Type} [Aperture.PRA.Ops M]

theorem complementAtomsExact (B:Nat→M→Prop){n:Nat}(r:Relation n)(xs:Fin n→M):
    modelHolds B (complementAtoms r) xs ↔ modelHolds (fun X x=>¬B X x) r xs:=by
  induction r with
  | check p=>rfl
  | mem X p=>rfl
  | imp p q ih jh=>exact imp_congr (ih xs) (jh xs)
  | neg p ih=>exact not_congr (ih xs)
  | all p ih=>exact forall_congr' fun a=>ih (Fin.cases a xs)

theorem FullInduction.complement {B:Nat→M→Prop}(I:FullInduction B):
    FullInduction (fun X x=>¬B X x):=by
  intro n r xs h k x
  exact (complementAtomsExact B r _).mp
    (I (complementAtoms r) xs ((complementAtomsExact B r _).mpr h)
      (fun j hj=>(complementAtomsExact B r _).mpr (k j ((complementAtomsExact B r _).mp hj))) x)

variable [Aperture.PRA.Model M]
theorem modelProgressive {B:Nat→M→Prop}(I:FullInduction B)(d X:Nat):
    modelHolds B (.imp (progressive (program d) X) (universalMem X)) Fin.elim0:=by
  change (∀ x, (∀ y, eval (program d) (Fin.cases y (Fin.cases x Fin.elim0))=O →
    B X (eval (.proj 0) (Fin.cases y (Fin.cases x Fin.elim0)))) →
    B X (eval (.proj 0) (Fin.cases x Fin.elim0))) →
    ∀ x,B X (eval (.proj 0) (Fin.cases x Fin.elim0))
  simp only [Equations.proj,Fin.cases_zero]
  intro prog x
  classical
  by_cases h:B X x
  · exact h
  · obtain ⟨z,nz,min⟩:=modelLeast (FullInduction.complement I) d X ⟨x,h⟩
    apply False.elim
    apply nz
    apply prog z
    intro y edge
    apply Classical.byContradiction
    intro ny
    apply min y _ ny
    exact edge

variable {T:Form→Prop}

/-- Exact shared transfinite-induction formula for the actual fixed-width
Arrow Floor primitive-recursive padded comparison. -/
theorem arrowFloorWF (d:Nat):
    L2Logic.ACA0.Derives T (wfF (program d)):=by
  apply gen1 (Γ:=[]) (X:=0) _ (by simp)
  change D T [] ((Relation.imp (progressive (program d) 0) (universalMem 0)).compile Fin.elim0)
  apply extractRelation (fun Dg=>(ZValue Dg).symm) (fun Dg t=>(succValue Dg t).symm)
  intro Dg
  letI := numberOps Dg
  letI := numberModel Dg
  exact modelProgressive (fullInduction Dg (ZValue Dg).symm (fun t=>(succValue Dg t).symm)) d 0

#print axioms arrowFloorWF
end L2Logic.ACA0.ArithmeticHenkin

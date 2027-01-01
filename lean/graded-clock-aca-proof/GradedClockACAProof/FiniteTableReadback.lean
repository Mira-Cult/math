import GradedClockACAProof.FiniteTableMinimum
import ArithmeticHenkin.DefinableDiagram
import GradedClockACAProof.RelationTruth

set_option autoImplicit false
namespace Aperture.Graded.Port.Numerical.GeneralUpper
open L2Logic L2Logic.L2 L2Logic.ACA0.Context
open L2Logic.Arithmetized L2Logic.Arithmetized.Cone
open L2Logic.ACA0.ArithmeticHenkin
open Aperture.Bridge Aperture.PRA Aperture.Graded.ArrowFloor.Candidate
open PALogic.Spec.PA (Term)

theorem allCodeMinimum {Θ : L2.Form→Prop} (Dg : LogicalDiagram Θ)
    (n d : Nat) (positive : 0<n)
    (tables : ∀ q∈tableContext n d,Dg.Has q) :
    letI := numberOps Dg
    (∃ x,predicateAssignment Dg 1 x) →
    ∃ x,predicateAssignment Dg 1 x ∧
      ∀ y,predicateAssignment Dg 1 y→at2 (orderPR n d) y x≠O := by
  letI := numberOps Dg
  letI := numberModel Dg
  have h := Dg.apply (minimumFromTables n d positive) tables
  have h' := (relationTruth Dg (ZValue Dg).symm (fun t=>(succValue Dg t).symm)
    (good 1 entire (.check (orderPR n d))) Fin.elim0).mp h
  change modelHolds (predicateAssignment Dg) (.imp (occupied 1 entire) (.ex (least 1 entire (.check (orderPR n d))))) _ at h'
  simp only [modelHolds, occupied, modelEx, least, member, modelAnd, entire, Equations.proj,
    Fin.cases_zero, imp_self, and_true] at h'
  intro occ
  have hmin := h' occ
  obtain ⟨x,hx,hm⟩ := hmin
  refine ⟨x,hx,?_⟩
  intro y hy
  have v := hm y
  simp [Relation.and, Relation.project, modelHolds, projectPR, composeInputs, Equations.comp, Equations.proj, other, firstTwo] at v
  exact v hy

#print axioms allCodeMinimum
end Aperture.Graded.Port.Numerical.GeneralUpper

namespace L2Logic.ACA0.DefinableSets
open L2Logic.L2 L2Logic.ACA0.ArithmeticHenkin L2Logic.ACA0.Context
open PALogic.PRRepresentation PALogic.Spec.PA
open Aperture.PRA Aperture.Graded.ArrowFloor.Candidate
open Aperture.Graded.Port.Numerical.GeneralUpper Aperture.Graded.Port.Numerical

/-- The actual numerical graph formula for the literal all-code
comparator on the named elements of an arbitrary arithmetic model.
Every model element is named; the theorem is not restricted to
standard numerals. -/
theorem namedMinimum {M : Type} {A : Arithmetic M} {P Q : M→Prop}
    (H : PAWithPredicates A P Q) (a : NEnv M) (s : SEnv A P Q)
    (na : Repeated a) (ns : Repeated s) (n d : Nat) (positive : 0<n)
    (tables : ∀ q∈tableContext n d,holds A q a s)
    (nonempty : ∃ x,(s 1).val x) :
    ∃ i,(s 1).val (a i) ∧ ∀ j,(s 1).val (a j) →
      ¬holds A (graph (orderPR n d) (args2 (.var j) (.var i)) (.num 1)) a s := by
  let Dg := (diagram H a s na ns).toLogicalDiagram
  letI := numberOps Dg
  have ht : ∀ q∈tableContext n d,Dg.Has q := tables
  obtain ⟨v,hv⟩:=nonempty
  obtain ⟨i,hi⟩:=Repeated.surjective na v
  have occ : ∃ x,predicateAssignment Dg 1 x := by
    refine ⟨mkNumber Dg (.var i),(memNumber Dg 1 _).mpr ?_⟩
    change (s 1).val (a i)
    rwa [hi]
  obtain ⟨x,hx,hm⟩:=allCodeMinimum Dg n d positive ht occ
  let r := readNumber H a s na ns x
  obtain ⟨w,hw⟩:=Repeated.surjective na r
  have ex : mkNumber Dg (.var w)=x := by
    apply readNumber_injective H a s na ns
    exact hw
  rw [←ex] at hx hm
  refine ⟨w,(memNumber Dg 1 _).mp hx,?_⟩
  intro j hj edge
  have hmem : predicateAssignment Dg 1 (mkNumber Dg (.var j)) :=
    (memNumber Dg 1 _).mpr hj
  apply hm _ hmem
  have ee := (evalGraphHas Dg (orderPR n d) (args2 (.var j) (.var w)) (.num 1)).mpr edge
  change _ = mkNumber Dg (.succ .zero) at ee
  rw [←succValue Dg,←ZValue Dg] at ee
  exact ee

#print axioms namedMinimum
end L2Logic.ACA0.DefinableSets

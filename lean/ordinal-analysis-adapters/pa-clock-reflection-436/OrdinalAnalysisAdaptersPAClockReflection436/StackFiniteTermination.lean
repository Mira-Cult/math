import OrdinalAnalysisAdaptersPAClockReflection436.StackRankModel
import OrdinalAnalysisAdaptersPAClockReflection436.CNFFiniteTI

/-! Every external finite input of the actual literal stack halts in every
model of full first-order arithmetic induction. No uniform internal
quantification over the finite TI proofs is used. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3000000
namespace Aperture.PRA.LiteralDiagonal.Model
open Aperture.PRA Aperture.PRA.Packed Aperture.PRA.Packed.Course Aperture.PRA.Packed.Rows
open Aperture.Bridge Aperture.Code
open BeeperPA.Ordinal.Coding BeeperPA.Ordinal.Coding.Model
open OrdinalProperties.Goodstein.Coded OrdinalProperties.Goodstein.Model
open Aperture.Graded.ArrowFloor.Candidate Aperture.Graded.ArrowFloor.Model
open L2Logic.Arithmetized L2Logic.Arithmetized.Relation
open scoped Aperture.PRA.Packed
variable {M : Type} [Ops M] [Aperture.PRA.Model M]
attribute [local instance] Classical.propDecidable

theorem towerZeroModel : at1 towerPR (Z:M)=consN Z Z := by
  unfold at1 towerPR
  rw [Equations.recZ,pushPR,incE,pairE,Equations.zero];rfl

theorem towerSuccModel (n : M) : at1 towerPR (S n)=consN (at1 towerPR n) Z := by
  unfold at1 towerPR
  rw [Equations.recS,pushPR,incE,pairE,Equations.proj,Equations.zero];rfl

theorem towerDomain (n : Nat) : domainM (lit (n+1)) (at1 towerPR (lit n:M))=O := by
  induction n with
  | zero =>
    rw [show (lit 0:M)=Z from rfl,towerZeroModel]
    exact (domainConsIff _ _ _).mpr ⟨zeroDomain _,zeroDomain _,.inl rfl⟩
  | succ n ih =>
    change domainM (S (lit (n+1))) (at1 towerPR (S (lit n:M)))=O
    rw [towerSuccModel]
    exact (domainConsIff _ _ _).mpr ⟨ih,zeroDomain _,.inl rfl⟩

theorem startModel (n : M) :
    at1 startPR n=pairN (consN (at1 towerPR (S n)) Z) n := by
  unfold at1 startPR pushPR
  rw [pairE,incE,pairE,oneE,incE,Equations.proj,Equations.zero];rfl

theorem runRankDomain (n : Nat) (t : M) :
    domainM (lit (n+3)) (rankM (at2 runPR t (lit n:M)))=O := by
  apply Model.induction (fun t=>domainM (lit (n+3)) (rankM (at2 runPR t (lit n:M)))=O)
    (by unfold domainM rankM;pra_matrix)
  · rw [runModelZero,startModel,rankPair,reverseCons,reverseZero,appendZero]
    exact (domainConsIff _ _ _).mpr ⟨towerDomain (n+1),zeroDomain _,.inl rfl⟩
  · intro i ih
    rw [runModelSucc]
    by_cases h : F (at2 runPR i (lit n:M))=Z
    · rw [moveEmptyModel _ h];exact ih
    · exact (rankMove (n+2) _ h ih).1

def missingR : Relation 2 :=
  .all (.neg (eqF (one rankPR (two runPR (.proj 0) (.proj 2))) (.proj 1)))

theorem missingExact (B : Nat→M→Prop) (a n : M) :
    property B missingR (Fin.cases n Fin.elim0) a ↔
      ∀ t, rankM (at2 runPR t n)≠a := by
  unfold property missingR
  simp only [modelHolds,eqModel,oneE,twoE,Equations.proj,Fin.cases_zero]
  rfl

theorem fixedInputHalts {B : Nat→M→Prop} (I : FullInduction B) (n : Nat) :
    ∃ t : M, at2 remainingPR (lit n) t=Z := by
  by_contra no
  have nn (t : M) : F (at2 runPR t (lit n:M))≠Z := fun h=>no ⟨t,(remainingModel _ _).trans h⟩
  have pg : Progressive (n+3) (property B missingR (Fin.cases (lit n:M) Fin.elim0)) := by
    intro a da prev
    apply (missingExact B a (lit n)).mpr
    intro t h
    have step := rankMove (n+2) (at2 runPR t (lit n:M)) (nn t) (runRankDomain n t)
    rw [← runModelSucc,h] at step
    exact (missingExact B _ _).mp (prev _ step.1 step.2) (S t) rfl
  have impossible := finiteTI I (n+3) missingR (Fin.cases (lit n:M) Fin.elim0) pg
    (rankM (at2 runPR Z (lit n:M))) (runRankDomain n Z)
  exact (missingExact B _ _).mp impossible Z rfl

#print axioms runRankDomain
#print axioms fixedInputHalts
end Aperture.PRA.LiteralDiagonal.Model

import OrdinalAnalysisAdaptersPAClockReflection436.CNFCanonicalProof
import OrdinalAnalysisAdaptersPAClockReflection436.StackUniformRank
import OrdinalAnalysisAdaptersPAClockReflection436.ReverseGraphStop

/-! One fixed source-theory template converts the canonical finite TI
instance at n+3 for the rank-omission predicate into the actual graph
termination statement for input n. The cutoff and input are numerical
variables, not external standard numerals. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 5000000
namespace Aperture.PRA.LiteralDiagonal.Model.Final
open Aperture.PRA Aperture.PRA.Packed Aperture.PRA.Packed.Rows Aperture.Bridge Aperture.Code
open Aperture.Graded.ArrowFloor.Candidate Aperture.Graded.ArrowFloor.Model
open BeeperPA.Ordinal.Coding BeeperPA.Ordinal.Coding.Model BeeperPA.Ordinal.Coding.Model.Canonical
open OrdinalProperties.Goodstein.Coded OrdinalProperties.Goodstein.Model
open L2Logic.PredicateMacro
open OrdinalAnalysis.PAReflection.Reverse (haltPredTwo)
open scoped Aperture.PRA.Packed
variable {M:Type} [Aperture.PRA.Ops M] [Aperture.PRA.Model M]
attribute [local instance] Classical.propDecidable

def rankEqPR : PR 3 := eqIf (one rankPR (two runPR (.proj 0) (.proj 2))) (.proj 1) (constant 1) .zero
def missing : Macro 2 := .all (.neg (.check rankEqPR (trio (v 0) (v 1) (v 2))))
def tiInput : Macro 1 := insert missing (subst ti (fun _=>.succ (.succ (.succ (v 0))))) (fun _=>v 0)
def halt : Macro 1 := .neg (.all (.neg (.check haltPredTwo (duo (v 1) (v 0)))))
def final : Macro 0 := .all (.imp tiInput halt)

theorem missingModel (P : M→Prop) (n a : M) :
    holds P missing (Fin.cases a (Fin.cases n Fin.elim0)) ↔ ∀ t,rankM (at2 runPR t n)≠a := by
  simp only [missing,holds]
  apply forall_congr' fun t=>?_
  have vec : (fun i=>(trio (v 0:Arg 3) (v 1) (v 2) i).val (Fin.cases t (Fin.cases a (Fin.cases n Fin.elim0))))=push t (push a (push n Fin.elim0)) := by
    funext i;exact Fin.cases rfl (fun j=>Fin.cases rfl (fun k=>Fin.cases rfl (fun z=>z.elim0) k) j) i
  rw [vec]
  unfold rankEqPR
  simp only [eqIfE',oneE,twoE,Equations.proj,constE,Equations.zero]
  change (¬ (if rankM (at2 runPR t n)=a then O else Z)=O) ↔ _
  by_cases h : rankM (at2 runPR t n)=a
  · rw [ite_eq_left h];simp [h]
  · rw [ite_eq_right h];simp [h,show (Z:M)≠O from fun e=>Equations.nz _ e.symm]

theorem haltModel (P : M→Prop) (n : M) : holds P halt (Fin.cases n Fin.elim0) ↔ ∃ t, at2 remainingPR n t=Z := by
  simp only [halt,holds]
  rw [Classical.not_forall_not]
  apply exists_congr fun t=>?_
  have vec : (fun i=>(duo (v 1:Arg 2) (v 0) i).val (Fin.cases t (Fin.cases n Fin.elim0)))=push n (push t Fin.elim0) := by
    funext i;exact Fin.cases rfl (fun j=>Fin.cases rfl (fun z=>z.elim0) j) i
  rw [vec]
  change at2 haltPredTwo n t=O ↔ _
  unfold haltPredTwo at2
  simp only [eqIfE',twoE,Equations.proj,constE,Equations.zero]
  change (if at2 remainingPR n t=Z then O else Z)=O ↔ at2 remainingPR n t=Z
  by_cases h : at2 remainingPR n t=Z
  · rw [ite_eq_left h];simp [h]
  · rw [ite_eq_right h];simp [h,show (Z:M)≠O from fun e=>Equations.nz _ e.symm]

theorem tiInputModel (P : M→Prop) (n : M) :
    holds P tiInput (Fin.cases n Fin.elim0) ↔
      (ProgressiveD (S (S (S n))) (fun a=>∀ t,rankM (at2 runPR t n)≠a) →
      ∀ a,domainM (S (S (S n))) a=O→∀ t,rankM (at2 runPR t n)≠a) := by
  rw [tiInput,holdsInsert,holdsSub]
  have ve : (fun _ : Fin 1=>Arg.val (.succ (.succ (.succ (v 0))):Arg 1) (Fin.cases n Fin.elim0))=Fin.cases (S (S (S n))) Fin.elim0 := by
    funext i;exact Fin.cases rfl (fun z=>z.elim0) i
  rw [ve,tiExactM]
  have vp : (fun a=>holds P missing (Fin.cases a (fun _=>Arg.val (v 0:Arg 1) (Fin.cases n Fin.elim0))))=(fun a=>∀ t,rankM (at2 runPR t n)≠a) := by
    funext a;apply propext
    change holds P missing (Fin.cases a (fun _=>n)) ↔ _
    have ee : (fun _ : Fin 1=>n)=Fin.cases n Fin.elim0 := by funext i;exact Fin.cases rfl (fun z=>z.elim0) i
    rw [ee,missingModel]
  constructor
  · intro h pg a ha
    have p := pg
    rw [←vp] at p
    exact congrFun vp a ▸ h p a ha
  · intro h pg a ha
    have p := pg
    rw [vp] at p
    exact (congrFun vp a).symm ▸ h p a ha

theorem finalModel (P : M→Prop) : holds P final Fin.elim0 := by
  intro n h
  apply (haltModel P n).mpr
  by_contra no
  have nn (t : M) : F (at2 runPR t n)≠Z := fun z=>no ⟨t,(remainingModel _ _).trans z⟩
  have pg : ProgressiveD (S (S (S n))) (fun a=>∀ t,rankM (at2 runPR t n)≠a) := by
    intro a da prev t ht
    have step := rankMoveD (S (S n)) (at2 runPR t n) (nn t) (runRankDomainD n t)
    rw [←runModelSucc,ht] at step
    exact prev _ step.1 step.2 (S t) rfl
  exact (tiInputModel P n).mp h pg _ (runRankDomainD n Z) Z rfl

#print axioms finalModel
end Aperture.PRA.LiteralDiagonal.Model.Final

namespace Aperture.PRA.LiteralDiagonal.Model.Final
open L2Logic.PredicateMacro L2Logic.L2
open SchemaProofReplay.L2Logic.ACA0.ArithmeticHenkin
open Aperture.PRA
/-- Actual fixed finite source proof data of the final local template. -/
theorem finalProof : Nonempty (PALogic.Schematic.Derives (compile final Fin.elim0)) := by
  apply PALogic.Schematic.diagramComplete
  intro s
  let Dg:=s.diagram
  let : Aperture.PRA.Ops (Number Dg) := numberOps Dg
  let : Aperture.PRA.Model (Number Dg) := numberModel Dg
  have hz := (ZValue Dg).symm
  have hs := fun t=>(succValue Dg t).symm
  apply (macroTruth Dg hz hs final Fin.elim0).mpr
  have vv : (fun i:Fin 0=>mkNumber Dg (Fin.elim0 i))=Fin.elim0:=by funext i;exact i.elim0
  rw [vv]
  exact finalModel _
#print axioms finalProof
end Aperture.PRA.LiteralDiagonal.Model.Final

import ArithmeticHenkin.ArithSetSaturation
import GradedClockACAProof.RelationTruth
import ArithmeticHenkin.CanonicalPRAInduction
import L2Logic.RelationComprehension
import L2Logic.PRWellFoundedness

/-! A definable predicate in a full arithmetic Henkin diagram has a
named representative, and opening rows quantify over all such
representatives. The arithmetic model need not be standard. -/
set_option autoImplicit false
namespace L2Logic.ACA0.ArithmeticHenkin
open L2Logic.L2 L2Logic.ACA0.Context
open L2Logic.Arithmetized L2Logic.Arithmetized.Relation
open L2Logic.ACA0.PRWellFoundedness
open PALogic.Spec.PA (Term)
open PALogic.PRRepresentation PALogic.PAControls Aperture.Bridge
open Aperture.PRA Aperture.Graded.ArrowFloor.Candidate

theorem arithSetNoop (p : Form) (X Y : Nat) (a : IsArith p)
    (fresh : X ∉ p.freeSetVars) : p.subst1 X Y = p := by
  induction p with
  | eq t u | lt t u => rfl
  | mem t z =>
    have ne : z ≠ X := Ne.symm (by simpa [Form.freeSetVars] using fresh)
    simp [Form.subst1,ne]
  | imp p q ih jh =>
    simp only [Form.freeSetVars,List.mem_append,not_or] at fresh
    rw [Form.subst1,ih a.1 fresh.1,jh a.2 fresh.2]
  | neg p ih => exact congrArg Form.neg (ih a fresh)
  | all0 x p ih => exact congrArg (Form.all0 x) (ih a fresh)
  | all1 x p ih => exact False.elim a

theorem modelRename {M : Type} [Aperture.PRA.Ops M] [Aperture.PRA.Model M]
    (B : Nat → M → Prop) {n : Nat} (r : Relation n) (X Y : Nat) (xs : Fin n → M) :
    modelHolds B (renameSet r X Y) xs ↔ modelHolds (fun Z => B (if Z=X then Y else Z)) r xs := by
  induction r with
  | check p | mem _ p => rfl
  | imp p q ih jh => exact imp_congr (ih xs) (jh xs)
  | neg p ih => exact not_congr (ih xs)
  | all p ih => exact forall_congr' fun a=>ih (Fin.cases a xs)

variable {Θ : Form → Prop} (Dg : SetDiagram Θ)
local notation "D₀" => Dg.toLogicalDiagram

theorem allSetRelation {n : Nat} (r : Relation n) (ts : Fin n → Term) (X : Nat) :
    letI := numberOps D₀
    Dg.Has (.all1 X (r.compile ts)) ↔ ∀ Y,
      modelHolds (fun Z => predicateAssignment D₀ (if Z=X then Y else Z)) r
        (fun i => mkNumber D₀ (ts i)) := by
  letI := numberOps D₀
  letI := numberModel D₀
  rw [Dg.allSetHas (compile_arith r ts)]
  apply forall_congr'
  intro Y
  rw [compileRenameSet,relationTruth D₀ (ZValue D₀).symm (fun t => (succValue D₀ t).symm),
    modelRename]

def fiberRel {m : Nat} (r : Relation (m+1)) (Y : Nat) : Relation (m+1) :=
  .and (.imp (.mem Y (.proj 0)) r) (.imp r (.mem Y (.proj 0)))

theorem fiberRelProof {m : Nat} (r : Relation (m+1)) (ts : Fin m → Term) (Y x : Nat)
    (fresh : ∀ i,x ∉ (ts i).vars) :
    D Θ [relationFiberSpec r ts Y x] ((Relation.all (fiberRel r Y)).compile ts) := by
  apply allCompileIntroFresh _ _ (boundNums (.iff (.mem (.var x) Y)
    (r.compile (Fin.cases (.var x) ts))))
  intro z hz _ _
  let Γ := [relationFiberSpec r ts Y x]
  have h : D Θ Γ (relationFiberSpec r ts Y x) := hyp (by simp [Γ])
  -- Both directions are needed under a newly introduced premise.
  apply (under Θ Γ).and_intro
  · apply introImp
    let Δ := Γ++[((Relation.mem Y (.proj 0) : Relation (m+1)).compile (Fin.cases (.var z) ts))]
    have hΔ : D Θ Δ (relationFiberSpec r ts Y x) := weaken h (fun q hq=>List.mem_append_left _ hq)
    have readΔ := relationFiberAtVar r ts Y x z hΔ fresh hz
    have val : D Θ Δ ((Relation.mem Y (.proj 0) : Relation (m+1)).compile (Fin.cases (.var z) ts)) :=
      hyp (by simp [Δ])
    exact readΔ.mp ((memCompileValue _ _ _ _ (eqRefl _)).mp val)
  · apply introImp
    let Δ := Γ++[r.compile (Fin.cases (.var z) ts)]
    have hΔ : D Θ Δ (relationFiberSpec r ts Y x) := weaken h (fun q hq=>List.mem_append_left _ hq)
    have readΔ := relationFiberAtVar r ts Y x z hΔ fresh hz
    exact (memCompileValue _ _ _ _ (eqRefl _)).mpr (readΔ.mpr (hyp (by simp [Δ])))

theorem namedFiber {m : Nat} (r : Relation (m+1)) (xs : Fin m → Number D₀) :
    letI := numberOps D₀
    ∃ Y, ∀ a, predicateAssignment D₀ Y a ↔
      modelHolds (predicateAssignment D₀) r (Fin.cases a xs) := by
  letI := numberOps D₀
  letI := numberModel D₀
  let ts : Fin m → Term := fun i=>representative D₀ (xs i)
  let x := bound ts .zero
  have fresh (i : Fin m) : x ∉ (ts i).vars := by
    intro h
    exact Nat.lt_irrefl _ (boundArg ts .zero i x h)
  let p := r.compile (Fin.cases (.var x) ts)
  let X := freshVar p.freeSetVars
  have fr : X ∉ p.freeSetVars := freshVar_not_mem _
  have a : IsArith p := compile_arith r _
  have ex : Dg.Has (.ex1 X (relationFiberSpec r ts X x)) :=
    Dg.toLogicalDiagram.proof (relationFiberDerives r ts X x fr)
  have ar : IsArith (relationFiberSpec r ts X x) := by
    change IsArith (.all0 x (.iff (.mem (.var x) X) p))
    simp [IsArith,Form.iff,Form.and,a]
  obtain ⟨Y,_,_,hy⟩ := Dg.arithWitness ar ex
  have eq : (relationFiberSpec r ts X x).subst1 X Y = relationFiberSpec r ts Y x := by
    change (.all0 x (.iff (.mem (.var x) X) p) : Form).subst1 X Y =
      .all0 x (.iff (.mem (.var x) Y) p)
    simp [Form.iff,Form.and,Form.subst1,arithSetNoop p X Y a fr]
  rw [eq] at hy
  have hf := Dg.toLogicalDiagram.apply (fiberRelProof r ts Y x fresh) (by
    intro q hq; rw [List.mem_singleton.mp hq]; exact hy)
  have h := (relationTruth D₀ (ZValue D₀).symm (fun t=>(succValue D₀ t).symm) _ ts).mp hf
  have te : (fun i => mkNumber D₀ (ts i)) = xs := by
    funext i
    exact representativeExact D₀ _
  rw [te] at h
  refine ⟨Y,fun v=>?_⟩
  have k := (modelAnd _ _ _ _).mp (h v)
  simpa only [fiberRel,modelHolds,Equations.proj,Fin.cases_zero] using Iff.intro k.1 k.2

/-- Extraction with a finite context, using the stronger arithmetical
set witness saturation. A denial seeds the actual Hilbert consistency
construction; no standard model soundness is assumed. -/
theorem extractSetAt {Γ : List Form} {n : Nat} (r : Relation n) (ts : Fin n → Term)
    (truth : ∀ Dg : SetDiagram Θ, (∀ p ∈ Γ,Dg.Has p) →
      letI := numberOps Dg.toLogicalDiagram
      modelHolds (predicateAssignment Dg.toLogicalDiagram) r
        (fun i=>mkNumber Dg.toLogicalDiagram (ts i))) :
    D Θ Γ (r.compile ts) := by
  apply Classical.byContradiction
  intro h
  let s : SetSeed Θ := ⟨Γ++[.neg (r.compile ts)],fun bad=>h (fromDeny bad)⟩
  let Dg := s.diagram
  have denied : Dg.Has (.neg (r.compile ts)) := s.hasHyp (n:=0) (by simp [s,SetSeed.stage])
  have given : ∀ p ∈ Γ,Dg.Has p := fun p hp=>s.hasHyp (n:=0)
    (List.mem_append_left _ hp)
  let Dbase := Dg.toLogicalDiagram
  exact Dbase.clash ((relationTruth Dbase (ZValue Dbase).symm (fun t=>(succValue Dbase t).symm)
    r ts).mpr (truth Dg given)) denied

#print axioms namedFiber
#print axioms extractSetAt
end L2Logic.ACA0.ArithmeticHenkin

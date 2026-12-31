import StockProvability.Representation
import GradedClockReflection.StockUpper

/-! Same-sort literal consistency implication for the exact controlled
termination matrix. The final source-specific lower endpoint supplies
the PR seed and verified native path theorem; no standard-number
assumption is made in this model argument. -/
namespace GradedClockReflection.Consistency
open StockProvability.Representation
open Z3Source Z3Source.Diagram
open Aperture.Bridge Aperture.Formula Aperture.Names Aperture.Names.Mixed
open Aperture.Names.Mixed.Numerics
open Aperture.Graded Aperture.PRA
open GradedClockReflection.Matrix GradedClockReflection.Henkin GradedClockReflection.StockUpper
noncomputable section

theorem matrixZero {X : Type} [Ops X] [Model X] (g : Nat) (b n : X)
    (hg : F (G b) = Aperture.PRA.lit g)
    (hlegal : at1 (Wide.legalCode g) (at2 addressPR n b)=O) :
    at2 (gradeMatrix g) n b = Z := by
  unfold at2 gradeMatrix rejectMatrix
  rw [eqIfSame]
  · have hx : at2 (fixedTest g) n b = O := by
      unfold fixedTest at2
      rw [oneE]
      simp only [pra_eval]
      unfold addressPR at2 at hlegal
      rw [incE] at hlegal
      exact hlegal
    rw [eqIfDiff]
    · simp only [pra_eval]
    · change at2 (fixedTest g) n b ≠ Aperture.PRA.eval .zero _
      rw [Equations.zero,hx]
      exact Equations.nz _
  · simp only [pra_eval]
    exact hg

/-- A source-specific PR checker and its actual always-legal
contradiction seed. These are exact operational premises; the
consistency implication itself is not supplied. -/
def CheckerSeedLaw (g : Nat) (q : PR 1) : Prop :=
  ∀ B : Base, ∀ p : Q B, at1 q p=O →
    ∃ b : Q B, F (G b)=Aperture.PRA.lit g ∧
      ∀ n : Q B, at1 (Wide.legalCode g) (at2 addressPR n b)=O

theorem modelConsequence (B : Base) (g : Nat) (q : PR 1)
    (law : CheckerSeedLaw g q) (h : B.table.truth (sentence (gradeMatrix g))) :
    B.table.truth (noAccept q) := by
  apply (noAcceptSays B.table B.enough q).mpr
  intro p hp
  have haccept := (correct (B:=B)).mp hp
  rw [liftArgs,lit_next,lit_zero] at haccept
  have e0 : (Numerics.lit B ∘ (Fin.elim0 : Terms 0)) = Fin.elim0 :=
    funext (fun i => Fin.elim0 i)
  rw [e0] at haccept
  change at1 q (Numerics.lit B p) = Numerics.S 0 at haccept
  rw [←praZero B,←praSucc] at haccept
  obtain ⟨b,hg,hlegal⟩ := law B _ haccept
  obtain ⟨n,hn⟩ := (sentenceSays B.table B.enough _).mp h (raw b)
  have eqn := graphValue B (gradeMatrix g) b n (.succ .zero) hn
  rw [lit_next,lit_zero,←praZero B,←praSucc,matrixZero g b _ hg (hlegal _)] at eqn
  exact Equations.nz _ eqn.symm

/-- Actual source derivation of controlled termination ⇒ represented
consistency, once the already-verified numerical seed law is imported. -/
theorem implicationStock {k : Nat} (hk : 2≤k) (g : Nat) (q : PR 1)
    (law : CheckerSeedLaw g q) :
    ∃ f : Pf, infer (Ctx.empty k) f =
      some ⟨[],[.imp (sentence (gradeMatrix g)) (noAccept q)]⟩ := by
  have hw : (Fm.imp (sentence (gradeMatrix g)) (noAccept q)).wf (Ctx.empty k)=true := by
    simp [Fm.wf,sentenceWf hk,noAcceptWf hk]
  apply (iffHenkin hw).mpr
  intro M
  let B : Base := ⟨k,hk,M⟩
  exact (Says.arr (Says.same _) (Says.same _) ⟨Ctx.empty k,by simp [Ctx.empty],hw⟩).mpr
    (modelConsequence B g q law)

#print axioms modelConsequence
#print axioms implicationStock
end
end GradedClockReflection.Consistency

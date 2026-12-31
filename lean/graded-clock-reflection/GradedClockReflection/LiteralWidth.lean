import GradedClockReflection.Width
import StockProvability.NumericalPi2
import GradedClockReflection.WidthSpecialization

/-! Literal width restriction of the exact all-width controlled
matrix (same parameterized Wide recognizer). Equality with the
specialized fixed-width code holds in arbitrary arithmetic models. -/
namespace GradedClockReflection.LiteralWidth
open Aperture.Bridge Aperture.Code Aperture.PRA
open Aperture.Names Aperture.Names.Mixed Aperture.Names.Mixed.Numerics
open Aperture.Graded.PrimitiveDescent.Encoded
open GradedClockReflection.Henkin GradedClockReflection.Matrix GradedClockReflection.StockUpper
open GradedClockReflection.Width
open StockProvability.NumericalPi2 (exactRepresentation)
open Z3Source Z3Source.Diagram

def literalWidthMatrix (g d : Nat) : PR 2 :=
  eqIf (one first (.proj 1)) (constant d) (gradeMatrix g) (constant 1)

theorem sameTest {M : Type} [Ops M] [Model M] (g d : Nat) (b n : M)
    (h : F b=Aperture.PRA.lit d) :
    at2 (fixedTest g) n b=at2 (widthTest g d) n b := by
  unfold at2 fixedTest widthTest
  rw [oneE,oneE]
  change at1 (Aperture.Graded.Wide.legalCode g) (at2 addressPR n b)=
    at1 (Aperture.Graded.Code.legalCode g d) (at2 bareDigits n b)
  rw [addressAt,h,←bareAt]
  exact FixedWidth.sameValid g d _

theorem sameMatrix {M : Type} [Ops M] [Model M] (g d : Nat) (b n : M) :
    at2 (literalWidthMatrix g d) n b=at2 (widthMatrix g d) n b := by
  unfold at2 literalWidthMatrix widthMatrix
  by_cases hd : F b=Aperture.PRA.lit d
  · have hd' : Aperture.PRA.eval (one first (.proj 1)) (Aperture.PRA.push n (Aperture.PRA.push b Fin.elim0)) =
      Aperture.PRA.eval (constant d) (Aperture.PRA.push n (Aperture.PRA.push b Fin.elim0)) := by
      simpa only [pra_eval] using hd
    rw [eqIfSame _ _ _ _ _ hd',eqIfSame _ _ _ _ _ hd']
    unfold gradeMatrix rejectMatrix rejectWidth
    have eq : Aperture.PRA.eval (fixedTest g) (Aperture.PRA.push n (Aperture.PRA.push b Fin.elim0)) =
        Aperture.PRA.eval (widthTest g d) (Aperture.PRA.push n (Aperture.PRA.push b Fin.elim0)) :=
      sameTest g d b n hd
    simp only [Exec.eqvE,pra_eval,eq]
  · have hd' : Aperture.PRA.eval (one first (.proj 1)) (Aperture.PRA.push n (Aperture.PRA.push b Fin.elim0)) ≠
      Aperture.PRA.eval (constant d) (Aperture.PRA.push n (Aperture.PRA.push b Fin.elim0)) := by
      simpa only [pra_eval] using hd
    rw [eqIfDiff _ _ _ _ _ hd',eqIfDiff _ _ _ _ _ hd']

theorem literalSameSort (g d : Nat) :
    ∃ f : Pf, infer (Ctx.empty (g+2)) f=some ⟨[],[sentence (literalWidthMatrix g d)]⟩ := by
  apply (iffHenkin (sentenceWf (by omega) _)).mpr
  intro H
  let B : Base := ⟨g+2,by omega,H⟩
  have h := (iffHenkin (sentenceWf (by omega) _)).mp (sameSort g d) H
  apply (exactRepresentation B _).mpr
  intro b
  obtain ⟨n,hn⟩ := (exactRepresentation B _).mp h b
  exact ⟨n,(sameMatrix g d b n).trans hn⟩

#print axioms sameTest
#print axioms sameMatrix
#print axioms literalSameSort
end GradedClockReflection.LiteralWidth

import OriginalSeedRecoder.Arithmetic.PRARecode
import GradedClockReflection.Consistency

namespace GradedClockReflection.WideSeed
open StockProvability.Representation
open Aperture.Bridge Aperture.PRA Aperture.Graded
open Aperture.Graded.PrimitiveDescent.Encoded
open GradedClockReflection.Consistency GradedClockReflection.Henkin
open Aperture.Names.Mixed.Numerics
open Z3Source GradedClockReflection.Matrix GradedClockReflection.StockUpper

/-- Raw numerical wide-path guarantee; no restriction to standard
proof codes or standard stages of the source model. -/
def WideSeedLaw (g : Nat) (q : PR 1) : Prop :=
  ∀ B : Base, ∀ p : Q B, at1 q p=O →
    ∃ b : Q B, ∀ n : Q B,
      F (at2 allGrades n b)=Aperture.PRA.lit g ∧ at1 Wide.literalValid (at2 allGrades n b)=O

theorem wideAsFixed {M : Type} [Ops M] [Model M] (b n : M) :
    at2 allGrades n b = pairN (F (G b)) (S (at2 fixed n b)) := by
  rw [allAt,fixedAt]
  rfl

theorem seedLaw (g : Nat) (q : PR 1) (h : WideSeedLaw g q) :
    CheckerSeedLaw g q := by
  intro B p hp
  obtain ⟨b,hb⟩ := h B p hp
  have w := (hb Z).1
  rw [wideAsFixed,fstPair] at w
  refine ⟨b,w,?_⟩
  intro n
  have e := (hb n).2
  rw [allAt,w,Specialize.sameValid] at e
  unfold addressPR at2
  rw [incE]
  change at1 (Wide.legalCode g) (Aperture.PRA.S (at2 fixed n b))=O
  rw [fixedAt]
  exact e

theorem wideImplicationStock {k : Nat} (hk : 2≤k) (g : Nat) (q : PR 1)
    (h : WideSeedLaw g q) :
    ∃ f : Pf, infer (Ctx.empty k) f =
      some ⟨[],[.imp (sentence (gradeMatrix g)) (noAccept q)]⟩ :=
  implicationStock hk g q (seedLaw g q h)

#print axioms seedLaw
#print axioms wideImplicationStock
end GradedClockReflection.WideSeed

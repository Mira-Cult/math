import GradedClockReflection.Threshold
import GradedClockReflection.Union
import StockProvability.NumericalPi2

namespace GradedClockReflection.AbsoluteThreshold
open Aperture.Bridge Aperture.Formula Aperture.Model
open GradedClockReflection.Matrix GradedClockReflection.StockUpper
open StockProvability.NumericalPi2 (literalTruth)
open StockProvability.StandardConsistency
open Z3Source

theorem fixedTruth (g : Nat) (ρ : Env) : Aperture.Model.holds ρ (sentence (gradeMatrix g)) :=
  literalTruth _ (fixedPi2Truth g) ρ

theorem unionTruth (ρ : Env) : Aperture.Model.holds ρ (sentence unionMatrix) :=
  literalTruth _ unionPi2Truth ρ

theorem notRefuted (g : Nat) :
    ¬∃ q : Pf, infer (Ctx.empty (g+2)) q=some ⟨[],[.neg (sentence (gradeMatrix g))]⟩ := by
  rintro ⟨q,h⟩
  exact (Aperture.Model.singleton h initial) (fixedTruth g initial)

theorem strictThreshold (g : Nat) :
    (¬∃ f : Pf, infer (Ctx.empty (g+2)) f=some ⟨[],[sentence (gradeMatrix g)]⟩) ∧
    (∃ f : Pf, infer (Ctx.empty (g+3)) f=some ⟨[],[sentence (gradeMatrix g)]⟩) :=
  GradedClockReflection.Threshold.strictThreshold g (consistent g)

theorem noUnion : ¬∃ f : Pf, Support.inferOmega f=some ⟨[],[sentence unionMatrix]⟩ :=
  GradedClockReflection.Union.noUnion consistent

theorem unionNotRefuted :
    ¬∃ f : Pf, Support.inferOmega f=some ⟨[],[.neg (sentence unionMatrix)]⟩ := by
  rintro ⟨f,h⟩
  obtain ⟨k,hk⟩ := (Support.finiteSupport f _).mp h
  exact (Aperture.Model.singleton hk initial) (unionTruth initial)

#print axioms strictThreshold
#print axioms notRefuted
#print axioms noUnion
#print axioms unionNotRefuted
end GradedClockReflection.AbsoluteThreshold

import FiniteOrderAnalysis.ArithmeticGraph
import GradedClockReflection.AbsoluteThreshold
import GradedClockReflection.LiteralWidth

/-! The original controlled clock driver, now represented by a literal
arithmetical Pi2 formula with a bounded matrix in the 0,S,+,× language.
No alternate driver or proof predicate is introduced. -/
namespace GradedClockReflection.Arithmetic
open Z3Source
open Aperture.Names.Mixed.Numerics.ArithmeticSyntax
open GradedClockReflection.Matrix GradedClockReflection.StockUpper
open StockProvability.Logic StockProvability.Checker

def gradeFormula (g : Nat) := literalPi2 (gradeMatrix g)
def widthFormula (g d : Nat) := literalPi2 (GradedClockReflection.LiteralWidth.literalWidthMatrix g d)
def unionFormula := literalPi2 unionMatrix

theorem gradeEquivalence (g k : Nat) (hk : 2≤k) :
    ∃ p : Pf, infer (Ctx.empty k) p=some ⟨[],[Fm.iff (gradeFormula g) (sentence (gradeMatrix g))]⟩ :=
  literalIffDerives hk _

theorem widthEquivalence (g d k : Nat) (hk : 2≤k) :
    ∃ p : Pf, infer (Ctx.empty k) p=some ⟨[],[Fm.iff (widthFormula g d)
      (sentence (GradedClockReflection.LiteralWidth.literalWidthMatrix g d))]⟩ :=
  literalIffDerives hk _

theorem unionEquivalence (k : Nat) (hk : 2≤k) :
    ∃ p : Pf, infer (Ctx.empty k) p=some ⟨[],[Fm.iff unionFormula (sentence unionMatrix)]⟩ :=
  literalIffDerives hk _

theorem fixedWidth (g d : Nat) :
    ∃ p : Pf, infer (Ctx.empty (g+2)) p=some ⟨[],[widthFormula g d]⟩ :=
  (literalEquivalentProvability (k:=g+2) (by omega) _).mpr (GradedClockReflection.LiteralWidth.literalSameSort g d)

theorem nextSort (g : Nat) :
    ∃ p : Pf, infer (Ctx.empty (g+3)) p=some ⟨[],[gradeFormula g]⟩ :=
  (literalEquivalentProvability (k:=g+3) (by omega) _).mpr (GradedClockReflection.StockUpper.nextSort g)

theorem notStock (g : Nat) (consistent : ¬Prov (contradiction g)) :
    ¬∃ p : Pf, infer (Ctx.empty (g+2)) p=some ⟨[],[gradeFormula g]⟩ :=
  fun h=>GradedClockReflection.Threshold.notStock g consistent
    ((literalEquivalentProvability (k:=g+2) (by omega) _).mp h)

theorem strictThreshold (g : Nat) (consistent : ¬Prov (contradiction g)) :
    (¬∃ p : Pf, infer (Ctx.empty (g+2)) p=some ⟨[],[gradeFormula g]⟩) ∧
    (∃ p : Pf, infer (Ctx.empty (g+3)) p=some ⟨[],[gradeFormula g]⟩) :=
  ⟨notStock g consistent,nextSort g⟩

theorem absoluteThreshold (g : Nat) :
    (¬∃ p : Pf, infer (Ctx.empty (g+2)) p=some ⟨[],[gradeFormula g]⟩) ∧
    (∃ p : Pf, infer (Ctx.empty (g+3)) p=some ⟨[],[gradeFormula g]⟩) :=
  strictThreshold g (StockProvability.StandardConsistency.consistent g)

theorem noUnion (consistent : ∀ g, ¬Prov (contradiction g)) :
    ¬∃ p : Pf, Support.inferOmega p=some ⟨[],[unionFormula]⟩ := by
  rintro ⟨p,hp⟩
  obtain ⟨k,h⟩ := (Support.finiteSupport p _).mp hp
  let j:=max k 2
  have l : k≤j := Nat.le_max_left _ _
  have hj : 2≤j := Nat.le_max_right _ _
  have h' := Support.liftCheck h l
  obtain ⟨q,hq⟩ := (literalEquivalentProvability hj unionMatrix).mp ⟨p,h'⟩
  exact GradedClockReflection.Union.noFinite consistent j ⟨q,hq⟩

theorem absoluteNoUnion : ¬∃ p : Pf, Support.inferOmega p=some ⟨[],[unionFormula]⟩ :=
  noUnion StockProvability.StandardConsistency.consistent

theorem standardMeaning (p : Aperture.Bridge.PR 2) (ρ : Aperture.Model.Env) :
    Aperture.Model.holds ρ (literalPi2 p) ↔ ∀ b, ∃ n, Aperture.Bridge.test p n b=1 := by
  obtain ⟨q,hq⟩:=literalIffDerives (k:=2) (by decide) p
  have t := Aperture.Model.singleton hq ρ
  have equiv : Aperture.Model.holds ρ (literalPi2 p) ↔ Aperture.Model.holds ρ (sentence p) := ⟨t.1,t.2⟩
  exact equiv.trans
    ((Aperture.Model.allN (Aperture.Model.exN (Aperture.Model.represent p _ _)) ρ).trans
      (StockProvability.NumericalPi2.standardTruth p _ _))

theorem gradeTruth (g : Nat) (ρ : Aperture.Model.Env) :
    Aperture.Model.holds ρ (gradeFormula g) :=
  (standardMeaning (gradeMatrix g) ρ).mpr (fixedPi2Truth g)

theorem unionTruth (ρ : Aperture.Model.Env) :
    Aperture.Model.holds ρ unionFormula :=
  (standardMeaning unionMatrix ρ).mpr unionPi2Truth

theorem gradeNotRefuted (g : Nat) :
    ¬∃ p : Pf, infer (Ctx.empty (g+2)) p=some ⟨[],[.neg (gradeFormula g)]⟩ := by
  rintro ⟨p,hp⟩
  exact (Aperture.Model.singleton hp Aperture.Model.initial) (gradeTruth g _)

theorem unionNotRefuted :
    ¬∃ p : Pf, Support.inferOmega p=some ⟨[],[.neg unionFormula]⟩ := by
  rintro ⟨p,hp⟩
  obtain ⟨k,hk⟩ := (Support.finiteSupport p _).mp hp
  exact (Aperture.Model.singleton hk Aperture.Model.initial) (unionTruth _)

#print axioms fixedWidth
#print axioms strictThreshold
#print axioms absoluteThreshold
#print axioms absoluteNoUnion
#print axioms standardMeaning
#print axioms gradeNotRefuted
#print axioms unionNotRefuted
end GradedClockReflection.Arithmetic


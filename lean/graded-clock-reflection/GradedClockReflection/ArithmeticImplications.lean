import GradedClockReflection.Arithmetic

namespace GradedClockReflection.Arithmetic
open Z3Source Z3Source.Diagram
open Aperture.Names.Mixed.Numerics.ArithmeticSyntax
open StockProvability.Logic StockProvability.Representation
open GradedClockReflection.Matrix GradedClockReflection.StockUpper

def pureJudgment {k : Nat} (hk : 2≤k) (p : Aperture.Bridge.PR 2) : Sentence k :=
  ⟨literalPi2 p,literalPi2Wf hk p⟩

def representedJudgment {k : Nat} (hk : 2≤k) (p : Aperture.Bridge.PR 2) : Sentence k :=
  ⟨representedSentence p,representedWf hk p⟩

theorem pureToRepresented {k : Nat} (hk : 2≤k) (p : Aperture.Bridge.PR 2) :
    Prov (implies (pureJudgment hk p) (representedJudgment hk p)) := by
  apply truthProv
  intro M
  exact (implicationTruth M _ _).mpr (literalSameTruth hk p M).mp

theorem representedToPure {k : Nat} (hk : 2≤k) (p : Aperture.Bridge.PR 2) :
    Prov (implies (representedJudgment hk p) (pureJudgment hk p)) := by
  apply truthProv
  intro M
  exact (implicationTruth M _ _).mpr (literalSameTruth hk p M).mpr

theorem literalConsistencyImplication {k : Nat} (hk : 2≤k) (g : Nat) :
    ∃ q : Pf, infer (Ctx.empty k) q=some ⟨[],[.imp (gradeFormula g)
      (noAccept (GradedClockReflection.NativeLower.checker g))]⟩ := by
  let c : Sentence k := ⟨noAccept (GradedClockReflection.NativeLower.checker g),noAcceptWf hk _⟩
  have h : Prov (implies (representedJudgment hk (gradeMatrix g)) c) :=
    GradedClockReflection.NativeLower.nativeImplicationStock hk g
  exact StockProvability.Logic.trans (pureToRepresented hk (gradeMatrix g)) h

theorem literalUnionRestriction {k : Nat} (hk : 2≤k) (g : Nat) :
    ∃ q : Pf, infer (Ctx.empty k) q=some ⟨[],[.imp unionFormula (gradeFormula g)]⟩ := by
  have h : Prov (implies (representedJudgment hk unionMatrix) (representedJudgment hk (gradeMatrix g))) :=
    GradedClockReflection.Union.restriction hk g
  exact StockProvability.Logic.trans (pureToRepresented hk unionMatrix)
    (StockProvability.Logic.trans h (representedToPure hk (gradeMatrix g)))

#print axioms literalConsistencyImplication
#print axioms literalUnionRestriction
end GradedClockReflection.Arithmetic


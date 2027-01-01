import OrdinalAnalysis
import GradedClockReflection
import ControlledReflectionCapabilities.LiteralGradePi1Reflection

/-! Thin capability records for actual graded-clock reflection.
Existence of accepted Stock proof data and Prop-valued literal PRA
derivability are kept distinct. -/
namespace OrdinalAnalysisAdapters.ControlledReflection
open OrdinalAnalysis
open GradedClockReflection.Matrix GradedClockReflection.StockUpper
open GradedClockReflection.NativeLower StockProvability.Representation
open Z3Source

def stockPresentation (k : Nat) : JudgmentPresentation where
  name := "finite-order Stock calculus"
  Formula := Fm
  Judgment := Seq
  closed := fun f=>⟨[],[f]⟩
  derives := fun j=>∃ p : Pf, infer (Ctx.empty k) p=some j

def controlledFormula (g : Nat) := sentence (gradeMatrix g)
def consistencyFormula (g : Nat) := noAccept (checker g)
def conditionalFormula (g : Nat) := Fm.imp (controlledFormula g) (consistencyFormula g)

theorem controlledNextSort (g : Nat) :
    Capability.Derivation.LiteralObjectDerivation (stockPresentation (g+3))
      ((stockPresentation (g+3)).closed (controlledFormula g)) :=
  nextSort g

theorem controlledConsistencyImplication (g : Nat) :
    Capability.Derivation.LiteralObjectDerivation (stockPresentation (g+2))
      ((stockPresentation (g+2)).closed (conditionalFormula g)) :=
  nativeImplicationStock (by omega) g

theorem nextProofFamily :
    Capability.Derivation.ProofFamily
      (fun p (gf : Nat × Fm) => infer (Ctx.empty (gf.1+3)) p=some ⟨[],[gf.2]⟩)
      (fun g => (g,controlledFormula g)) :=
  ⟨nextSort⟩

theorem implicationProofFamily :
    Capability.Derivation.ProofFamily
      (fun p (gf : Nat × Fm) => infer (Ctx.empty (gf.1+2)) p=some ⟨[],[gf.2]⟩)
      (fun g => (g,conditionalFormula g)) :=
  ⟨fun g => nativeImplicationStock (by omega) g⟩

/-- The exact same represented formula is derivable at the next sort and
not derivable at the given sort, conditional only on consistency of
that specified Stock calculus. No proof-data printer is asserted. -/
theorem controlledStrictThreshold (g : Nat)
    (consistent : ¬StockProvability.Logic.Prov (StockProvability.Checker.contradiction g)) :
    (¬Capability.Derivation.LiteralObjectDerivation (stockPresentation (g+2))
      ((stockPresentation (g+2)).closed (controlledFormula g))) ∧
    Capability.Derivation.LiteralObjectDerivation (stockPresentation (g+3))
      ((stockPresentation (g+3)).closed (controlledFormula g)) :=
  GradedClockReflection.Threshold.strictThreshold g consistent

/-- Same source-sort proof using the literal width-guard of the original
all-width matrix, with the same private numerical driver. -/
theorem controlledFixedWidth (g d : Nat) :
    Capability.Derivation.LiteralObjectDerivation (stockPresentation (g+2))
      ((stockPresentation (g+2)).closed
        (sentence (GradedClockReflection.LiteralWidth.literalWidthMatrix g d))) :=
  GradedClockReflection.LiteralWidth.literalSameSort g d

/-- Literal proof-existence family indexed by standard grade and
standard width, with no claim of a recursive proof-data printer. -/
theorem widthProofFamily :
    Capability.Derivation.ProofFamily
      (fun p (gf : Nat × Fm) => infer (Ctx.empty (gf.1+2)) p=some ⟨[],[gf.2]⟩)
      (fun gd : Nat×Nat => (gd.1,sentence (GradedClockReflection.LiteralWidth.literalWidthMatrix gd.1 gd.2))) :=
  ⟨fun gd=>GradedClockReflection.LiteralWidth.literalSameSort gd.1 gd.2⟩

theorem controlledAbsoluteThreshold (g : Nat) :
    (¬Capability.Derivation.LiteralObjectDerivation (stockPresentation (g+2))
      ((stockPresentation (g+2)).closed (controlledFormula g))) ∧
    Capability.Derivation.LiteralObjectDerivation (stockPresentation (g+3))
      ((stockPresentation (g+3)).closed (controlledFormula g)) :=
  GradedClockReflection.AbsoluteThreshold.strictThreshold g

theorem gradeIndependence (g : Nat) :
    Capability.Strength.IndependenceSpec
      (fun f => (stockPresentation (g+2)).derives ((stockPresentation (g+2)).closed f))
      Fm.neg (Aperture.Model.holds Aperture.Model.initial) (controlledFormula g) :=
  ⟨GradedClockReflection.AbsoluteThreshold.fixedTruth g _,
    (GradedClockReflection.AbsoluteThreshold.strictThreshold g).1,
    GradedClockReflection.AbsoluteThreshold.notRefuted g⟩

theorem unionIndependence :
    Capability.Strength.IndependenceSpec
      (fun f => ∃ q : Pf, Support.inferOmega q=some ⟨[],[f]⟩)
      Fm.neg (Aperture.Model.holds Aperture.Model.initial) (sentence unionMatrix) :=
  ⟨GradedClockReflection.AbsoluteThreshold.unionTruth _,
    GradedClockReflection.AbsoluteThreshold.noUnion,
    GradedClockReflection.AbsoluteThreshold.unionNotRefuted⟩

theorem numericalPi2Meaning (p : Aperture.Bridge.PR 2) :
    Capability.Justification.FormulaMeaning (Aperture.Model.holds Aperture.Model.initial)
      (sentence p) (∀ b, ∃ n, Aperture.Bridge.test p n b=1) :=
  ⟨(Aperture.Model.allN (Aperture.Model.exN (Aperture.Model.represent p _ _)) _).trans
    (StockProvability.NumericalPi2.standardTruth p _ _)⟩

namespace NativePRA
open Aperture.Bridge Aperture.Code Aperture.PRA
open Aperture.Graded.PrimitiveDescent
open Aperture.PRA.Finite.Expr.Native
open Aperture.PRA.Finite.Checker.Adapter (entryAt)

def presentation : JudgmentPresentation where
  name := "plain object PRA"
  Formula := Object.Fm
  Judgment := Object.Fm
  closed := id
  derives := Object.Derives Object.plain []

def program (g : Nat) : PR 2 := Encoded.compose DescentReview.Raw.local01 (entryAt (constant g))
def formula (g : Nat) := bareMatrix g (checker g) (program g)
def accepted (g : Nat) (p : Nat) : Bool := decide (at1 (checker g) p=O)
def mark (g : Nat) (p n : Nat) := at2 (program g) n p
def before (g : Nat) (a b : Nat) : Bool := decide (at2 (Aperture.Levels.Widths.bare g) a b=O)
def truth (f : Object.Fm) : Prop := ∀ ν : Nat→Nat, f.holds ν

theorem arithmeticDescent (g : Nat) :
    Capability.Justification.LiteralArithmeticDescent presentation
      (formula g) truth (accepted g) (mark g) (before g) := by
  refine ⟨⟨?_⟩,levelContradiction g⟩
  constructor
  · intro h p n hp
    let ν := Object.extend p (Object.extend n (fun _=>0))
    have e := (readBare g (checker g) (program g) ν).mp (h ν)
    change decide (at2 (Aperture.Levels.Widths.bare g) (at2 (program g) (S n) p) (at2 (program g) n p)=O)=true
    apply decide_eq_true
    exact e (of_decide_eq_true hp)
  · intro h ν
    apply (readBare g (checker g) (program g) ν).mpr
    intro e
    exact of_decide_eq_true (h (ν 0) (ν 1) (decide_eq_true e))

end NativePRA

#print axioms controlledFixedWidth
#print axioms widthProofFamily
#print axioms controlledAbsoluteThreshold
#print axioms gradeIndependence
#print axioms unionIndependence
#print axioms numericalPi2Meaning
#print axioms controlledStrictThreshold
#print axioms controlledNextSort
#print axioms controlledConsistencyImplication
#print axioms nextProofFamily
#print axioms implicationProofFamily
#print axioms NativePRA.arithmeticDescent

/-! Literal arithmetic-only, bounded-matrix Π₂ witnesses. These are
the same capability contracts on the actual normalized formula instead
of the older least-relation PR representation. -/
namespace Arithmetical
open Aperture.Names.Mixed.Numerics.ArithmeticSyntax

theorem formulaMeaning (p : Aperture.Bridge.PR 2) :
    Capability.Justification.FormulaMeaning (Aperture.Model.holds Aperture.Model.initial)
      (literalPi2 p) (∀ b, ∃ n, Aperture.Bridge.test p n b=1) :=
  ⟨GradedClockReflection.Arithmetic.standardMeaning p Aperture.Model.initial⟩

theorem fixedWidth (g d : Nat) :
    Capability.Derivation.LiteralObjectDerivation (stockPresentation (g+2))
      ((stockPresentation (g+2)).closed (GradedClockReflection.Arithmetic.widthFormula g d)) :=
  GradedClockReflection.Arithmetic.fixedWidth g d

theorem nextSort (g : Nat) :
    Capability.Derivation.LiteralObjectDerivation (stockPresentation (g+3))
      ((stockPresentation (g+3)).closed (GradedClockReflection.Arithmetic.gradeFormula g)) :=
  GradedClockReflection.Arithmetic.nextSort g

theorem widthProofFamily :
    Capability.Derivation.ProofFamily
      (fun p (gf : Nat × Fm) => infer (Ctx.empty (gf.1+2)) p=some ⟨[],[gf.2]⟩)
      (fun gd : Nat×Nat => (gd.1,GradedClockReflection.Arithmetic.widthFormula gd.1 gd.2)) :=
  ⟨fun gd=>GradedClockReflection.Arithmetic.fixedWidth gd.1 gd.2⟩

theorem nextProofFamily :
    Capability.Derivation.ProofFamily
      (fun p (gf : Nat × Fm) => infer (Ctx.empty (gf.1+3)) p=some ⟨[],[gf.2]⟩)
      (fun g => (g,GradedClockReflection.Arithmetic.gradeFormula g)) :=
  ⟨GradedClockReflection.Arithmetic.nextSort⟩

theorem gradeIndependence (g : Nat) :
    Capability.Strength.IndependenceSpec
      (fun f => (stockPresentation (g+2)).derives ((stockPresentation (g+2)).closed f))
      Fm.neg (Aperture.Model.holds Aperture.Model.initial) (GradedClockReflection.Arithmetic.gradeFormula g) :=
  ⟨GradedClockReflection.Arithmetic.gradeTruth g _,
    (GradedClockReflection.Arithmetic.absoluteThreshold g).1,
    GradedClockReflection.Arithmetic.gradeNotRefuted g⟩

theorem unionIndependence :
    Capability.Strength.IndependenceSpec
      (fun f => ∃ q : Pf, Support.inferOmega q=some ⟨[],[f]⟩)
      Fm.neg (Aperture.Model.holds Aperture.Model.initial) GradedClockReflection.Arithmetic.unionFormula :=
  ⟨GradedClockReflection.Arithmetic.unionTruth _,
    GradedClockReflection.Arithmetic.absoluteNoUnion,
    GradedClockReflection.Arithmetic.unionNotRefuted⟩

#print axioms formulaMeaning
#print axioms fixedWidth
#print axioms nextSort
#print axioms widthProofFamily
#print axioms nextProofFamily
#print axioms gradeIndependence
#print axioms unionIndependence
end Arithmetical

end OrdinalAnalysisAdapters.ControlledReflection


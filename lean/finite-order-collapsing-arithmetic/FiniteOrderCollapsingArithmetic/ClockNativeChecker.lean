import FiniteOrderCollapsingArithmetic.ClockNativeObject
import OriginalSeedRecoder.Transport.NativeComplete

/-! The literal numerical proof checker and its existing seed compiler
feed the raw collapse comparator. No additional acceptance premise or
change to either numerical code is required. -/
namespace FiniteTrace.ClockNative.Raw.Checker
open Aperture.Bridge Aperture.Code Aperture.PRA Aperture.PRA.Object
open Aperture.Graded.PrimitiveDescent
open Aperture.PRA.Finite.Expr.Native
open Aperture.PRA.Finite.Checker.Adapter
open DescentReview.Native (falseSeq)
open FiniteTrace.ClockNative.Raw.Source

def checker (k : PR 1) : PR 1 := DescentReview.Q.accepts k Walk.arg falseSeq

def launch (k : PR 1) : PR 1 := Walk.via DescentReview.Raw.run01 (entryAt k)

/-- The existing grade/proof-pair checker supplies the literal raw graph
descent. Both the acceptance program and the launch are unchanged. -/
theorem pairedGraphDescent :
    Derives plain [] (graphFormula (DescentReview.Q.uniformFor falseSeq)
      DescentReview.Raw.run01) := by
  apply complete
  intro M o m sat ν ass
  simp only [graphFormula,Fm.holds,Tm.valOne,Tm.valTwo,Tm.valSucc,Tm.valZero,Tm.val]
  intro ok
  have z := sound (pair01By checkedMatrix) (M:=M) (fun _ a => False.elim a)
    ν (by intro q h; cases h)
  have h := ((readBoth _ _ _ _ ν).mp z ok).2
  rw [sourceSeatAt,sourceSeatAt]
  change at2 Aperture.Graded.Wide.literal _ _ = O
  simpa only [DescentReview.Raw.wide01,composed] using h

theorem pairedCollapse :
    Derives plain [] (collapseFormula (DescentReview.Q.uniformFor falseSeq)
      DescentReview.Raw.run01) :=
  collapseObjectDescent _ _ pairedGraphDescent

/-- Reindex to the exact ordinary bare numerical checker for any specified
grade expression, including a constant or the least admitted grade. -/
theorem graphDescent (k : PR 1) :
    Derives plain [] (graphFormula (checker k) (launch k)) := by
  apply complete
  intro M o m sat ν ass
  simp only [graphFormula,Fm.holds,Tm.valOne,Tm.valTwo,Tm.valSucc,Tm.valZero,Tm.val]
  intro ok
  have accepted := (pairAccept k falseSeq (ν 0)).mp ok
  let ρ := extend (at1 (entryAt k) (ν 0)) (extend (ν 1) (fun _ => Z))
  have z := sound (pair01By checkedMatrix) (M:=M) (fun _ a => False.elim a)
    ρ (by intro q h; cases h)
  have h := ((readBoth _ _ _ _ ρ).mp z accepted).2
  rw [sourceSeatAt,sourceSeatAt,launch,viaAt]
  change at2 Aperture.Graded.Wide.literal _ _ = O
  simpa only [DescentReview.Raw.wide01,composed,ρ,extend] using h

theorem collapse (k : PR 1) :
    Derives plain [] (collapseFormula (checker k) (launch k)) :=
  collapseObjectDescent _ _ (graphDescent k)

theorem fixedCollapse (g : Nat) :
    Derives plain [] (collapseFormula
      (DescentReview.Q.accepts (constant g) Walk.arg falseSeq)
      (launch (constant g))) :=
  collapse (constant g)

theorem unionCollapse :
    Derives plain [] (collapseFormula (DescentReview.Q.omegaFor falseSeq)
      DescentReview.Raw.minSeed) :=
  collapse DescentReview.Scan.grade

#print axioms pairedGraphDescent
#print axioms pairedCollapse
#print axioms graphDescent
#print axioms collapse
#print axioms fixedCollapse
#print axioms unionCollapse
end FiniteTrace.ClockNative.Raw.Checker

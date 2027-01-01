import OrdinalAnalysisAdaptersAggregateRealizerMathlib436.FormationCPSShape
import OrdinalAnalysisAdaptersAggregateRealizerMathlib436.FormationStageSearch
import OrdinalAnalysisAdaptersAggregateRealizerMathlib436.OrdinaryProofSearchComputability
import NativeQueryComputability.ClockSyntaxPR
import NativeQueryComputability.ExactReaderCode
import NativeReceiptAlignment

/-! The chosen accepted original clock source proof, exact native
reader code, CPS shape, and selected closed finite stage all have
literal total-recursive numerical realizations. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
namespace NativeLongAsk.OrderSemantic.ErasedSynthesis
open NativeLongAsk OrdinalAnalysis OrderFormation
open Aperture.Bridge Aperture.Code Aperture.ComputabilityBridge
open Aperture.Graded.PrimitiveDescent.Walk (sequent)
open NativeQuery.NativeCertificateSearch NativeQuery.NativeChronologicalOracle NativeQuery.ExactReaderMachine
open NativeQuery.NativeAnnotationErasure NativeLongAsk.FinitePlan.Numeric.HistoricalCodec
open NativeQuery.FormulaMachine Z3Source
open OpenAggregate
open scoped NativeQuery.NativeSyntaxPrimcodable
open NativeQuery.NativeSyntaxPrimcodable

def clockGrade (p : Nat×Nat) := p.1+2
def clockProgram (p : Nat×Nat) := Aperture.Graded.Code.program p.1 p.2
def clockTarget (p : Nat×Nat) := (clockGrade p,sequent ⟨[],[WO (Aperture.Formula.formula (clockProgram p))]⟩)

theorem clockGradeComputable : Computable clockGrade :=
  Primrec.nat_add.to_comp.comp Computable.fst (Computable.const 2)
theorem clockProgramSyntax : SyntaxPR clockProgram := syn_program Prod.fst Prod.snd Primrec.fst Primrec.snd

theorem clockTargetComputable : Computable clockTarget :=
  goalSequentComputableOfSerial clockGrade clockProgram clockGradeComputable clockProgramSyntax.to_comp

theorem clockGuardExact (p : Nat×Nat) (j : Nat) :
    guard (clockTarget p) j = decide (Accepts (clockGrade p) (clockProgram p) j) :=
  OpenAggregate.guardExact _ _ _

theorem clockGuardExists (p : Nat×Nat) : ∃ j,guard (clockTarget p) j=true := by
  obtain ⟨j,hj⟩ := enumerated (clockProofExists p.1 p.2)
  exact ⟨j,(clockGuardExact p j).trans (decide_eq_true hj)⟩

def clockIndex (p : Nat×Nat) := leastSearch (guard (clockTarget p)) (clockGuardExists p)

theorem clockIndexComputable : Computable clockIndex :=
  searchForTargetComputable clockTarget clockTargetComputable clockGuardExists

theorem clockIndexAccepts (p : Nat×Nat) : Accepts (clockGrade p) (clockProgram p) (clockIndex p) := by
  have H := (leastSearchCorrect (guard (clockTarget p)) (clockGuardExists p)).1
  change guard (clockTarget p) (clockIndex p)=true at H
  rw [clockGuardExact] at H
  exact of_decide_eq_true H

theorem clockIndexActual (p : Nat×Nat) :
    (chosenClockInput p.1 p.2).proof=decodedProof (clockIndex p) := by
  unfold chosenClockInput search
  apply NativeQuery.RecursiveCertificateSearch.searchFromExact _ _ _ _ (clockIndexAccepts p)
  · intro i hi ha
    have H := (leastSearchCorrect (guard (clockTarget p)) (clockGuardExists p)).2 i hi
    rw [clockGuardExact,decide_eq_true ha] at H
    contradiction
  · omega

theorem chosenClockInputExact (p : Nat×Nat) :
    suppliedInput clockGrade clockProgram clockIndex clockIndexAccepts p=chosenClockInput p.1 p.2 := by
  unfold suppliedInput
  have H := clockIndexActual p
  cases h : chosenClockInput p.1 p.2 with
  | mk pr pf hp =>
    simp only [h] at H
    have ep : pr=clockProgram p := by
      have hh := searchCode (p.1+2) (Aperture.Graded.Code.program p.1 p.2) (clockProofExists p.1 p.2)
      change (chosenClockInput p.1 p.2).code=_ at hh
      rw [h] at hh
      exact hh
    subst pr; subst pf; rfl

theorem chosenClockCodeComputable :
    Computable (fun p:Nat×Nat=>tCode (proofReader (chosenClockInput p.1 p.2)).term) := by
  have H := readerCodeComputable clockGrade clockProgram clockIndex clockIndexAccepts
    clockGradeComputable clockProgramSyntax clockIndexComputable
  exact H.of_eq fun p=>by rw [chosenClockInputExact]

theorem chosenClockTermComputable :
    Computable (fun p:Nat×Nat=>(proofReader (chosenClockInput p.1 p.2)).term) := by
  have H := decodeTermPrim.to_comp.comp chosenClockCodeComputable
  exact H.of_eq fun p=>by
    rw [←NativeQuery.NativeSourceReceiptExact.termCodeEq]
    exact decodeTermExact _

theorem chosenClockStageComputable :
    Computable (fun p:Nat×Nat=>chosenClockStage p.1 p.2) := by
  let t := fun p:Nat×Nat=>paddedSourceShapeTerm (proofReader (chosenClockInput p.1 p.2)).term
  have ht : Computable t := paddedSourceShapeTermComputable.comp chosenClockTermComputable
  have H : ∀ p:Nat×Nat,∃ tree : Aggregate.Tree (formation p.1) root,shape (treeTerm tree)=shape (t p) := by
    intro p
    rw [show shape (t p)=padShape (compiledRoot (proofReader (chosenClockInput p.1 p.2)).term) from paddedSourceShapeTermExact _]
    exact acceptedClockShapeExists _ _ _ (chosenClockExact p.1 p.2)
  apply (shapeStageComputable Prod.fst t Computable.fst ht H).of_eq
  intro p
  unfold chosenClockStage acceptedClockStage
  have E : shape (t p)=padShape (compiledRoot (proofReader (chosenClockInput p.1 p.2)).term) :=
    paddedSourceShapeTermExact _
  congr 1

#print axioms chosenClockTermComputable
#print axioms chosenClockStageComputable
end NativeLongAsk.OrderSemantic.ErasedSynthesis

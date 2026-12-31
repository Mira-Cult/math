import PhysicalChartCalibration
import FiniteOrderAnalysis.MasterGradePositions

/-! Exact Mathlib ordinal interpretation of the literal master's grade
roots and the rooted fixed-grade width-choice order. -/
namespace NativeQuery.NativeGradeRootOrdinals
open Aperture Aperture.Batch Aperture.Levels Aperture.Descent Aperture.Tree Aperture.KB
open NativeQuery.TreeOrdinalInterpretation NativeQuery.PhysicalChartCalibration
open NativeLongAsk.HistoricalQuietGraph NativeCalibration NativeConcreteOrdinal
open FiniteOrderAnalysis.MasterGradePositions
open Ordinal
noncomputable section

theorem gradeRootOrdinal (g : Nat) : Ordinal.typein master.lt (gradeRoot g)=gradeNorm (g+2) := by
  obtain ⟨a,b⟩ := exactMasterRoot g
  have lo := mono a
  have hi := mono b
  rw [positionRank,levelRank] at lo hi
  exact le_antisymm lo hi

theorem masterOrdinal : Ordinal.type master.lt = NativeQuery.LocalMasterSelector.unionCeiling := by
  apply le_antisymm
  · by_contra! h
    obtain ⟨x,hx⟩ := Ordinal.typein_surj master.lt h
    let g := (decode x).1+1
    have e : master.lt x (gradeRoot g) := (precedesRoot _ _).mpr (.inr (.inl (by dsimp [g]; omega)))
    have r := (Ordinal.typein_lt_typein (r:=master.lt)).mpr e
    rw [hx,gradeRootOrdinal] at r
    exact (not_lt_of_ge (Ordinal.le_iSup (fun g=>gradeNorm (g+2)) g)) r
  · apply Ordinal.iSup_le
    intro g
    rw [←gradeRootOrdinal]
    exact le_of_lt (Ordinal.typein_lt_type _ _)

theorem wideAtTop (g x : Nat) (h : x≠0) : (Graded.Wide.historyOrder g).lt x 0 := by
  change earlier (Graded.Wide.board g) x 0=true
  unfold earlier
  rw [show unpack 0=[] by simp [unpack],valid]
  cases hv : valid (Graded.Wide.board g) (unpack x)
  · simp
  · simp [tailNonzero _ |>.mpr h]

theorem fixedGradeCompare (g x y : Nat) :
    master.lt (encode g x) (encode g y) ↔ (Graded.Wide.historyOrder g).lt x y := by
  rw [masterLt,validMaster,validMaster,decoded,decoded]
  change (if valid (Graded.Wide.board g) (unpack x) then
    valid (Graded.Wide.board g) (unpack y)=true ∧
      (g<g ∨ g=g ∧ before (unpack x) (unpack y)=true)
    else valid (Graded.Wide.board g) (unpack y)=true ∨ encode g x < encode g y) ↔
      earlier (Graded.Wide.board g) x y=true
  have e : encode g x < encode g y ↔ x<y := by
    simpa [Graded.Wide.row] using Graded.Wide.rowLt g x y
  cases hx : valid (Graded.Wide.board g) (unpack x) <;>
    simp [earlier,hx,e]

theorem wideRootUpper (g : Nat) :
    position (Graded.Wide.historyOrder g) 0 ≼ position master (gradeRoot g) := by
  have b := mapBounded (E:=Graded.Wide.historyOrder g) (F:=master)
    (encode g) (fun _=>True) (fun _ _=>trivial) (fun h _=>(fixedGradeCompare _ _ _).mpr h)
    (position (Graded.Wide.historyOrder g) 0) (positionSpec _ _).1 (fun _ _=>trivial)
    (C:=below master (gradeRoot g)) (fun x hx=>(fixedGradeCompare _ _ _).mpr hx)
  exact compareRanks master b (positionSpec master (gradeRoot g)).2

theorem wideRootLower (g : Nat) :
    level (g+2) true ≼ position (Graded.Wide.historyOrder g) 0 := by
  have b := (Aperture.Levels.Zero.boards g true).2
  have p := compareRanks (Graded.Wide.historyOrder g)
    (Aperture.Bridge.labelBound (labels (Graded.Wide.board g))) (positionSpec (Graded.Wide.historyOrder g) 0).2
  exact Tree.trans b p

theorem wideRootOrdinal (g : Nat) :
    Ordinal.typein (Graded.Wide.historyOrder g).lt 0=gradeNorm (g+2) := by
  have a := mono (wideRootUpper g)
  have b := mono (wideRootLower g)
  rw [positionRank,positionRank,gradeRootOrdinal] at a
  rw [levelRank,positionRank] at b
  exact le_antisymm a b

theorem wideOrdinal (g : Nat) :
    Ordinal.type (Graded.Wide.historyOrder g).lt = gradeNorm (g+2)+1 := by
  rw [←wideRootOrdinal]
  let E := Graded.Wide.historyOrder g
  change Ordinal.type E.lt=Ordinal.typein E.lt 0+1
  rw [←segmentWhole E]
  apply le_antisymm
  · apply Ordinal.iSup_le
    intro x
    apply add_le_add _ (le_refl _)
    by_cases hx : x.val=0
    · rw [hx]
    · exact le_of_lt ((Ordinal.typein_lt_typein (r:=E.lt)).mpr (wideAtTop g _ hx))
  · exact Ordinal.le_iSup (fun x : {x : Nat // whole x}=>Ordinal.typein E.lt x.val+1) ⟨0,trivial⟩

theorem wideAcceptedExactly (g n : Nat) :
    Aperture.Levels.Zero.AcceptedAt g n ↔ g+3≤n := Aperture.Levels.Zero.sharp g n

#print axioms masterOrdinal
#print axioms gradeRootOrdinal
#print axioms wideOrdinal
#print axioms wideAcceptedExactly
end
end NativeQuery.NativeGradeRootOrdinals

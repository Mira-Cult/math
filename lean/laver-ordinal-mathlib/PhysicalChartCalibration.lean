import NativeExactRankSelector
import NativeExactMasterRankSelector
import NativeGraphSource
import NativeConcreteOrdinal
import TreeOrdinalInterpretation

/-! Exact physical chart calibration, separate from the independently
typed visible chart argument. This proof transports the concrete
physical tree ranks through the fair source and uses the already
checked exact finite-grade reader spectrum to bound the exponent. -/
namespace NativeQuery.PhysicalChartCalibration
open NativeQuery.TreeOrdinalInterpretation NativeCalibration NativeConcreteOrdinal
open NativeLongAsk.HistoricalQuietGraph NativeLazyReceipt.Semantic
open Aperture Aperture.Tree Aperture.Batch Aperture.Levels
open Ordinal
open scoped Ordinal
noncomputable section
theorem rankReflect {t u : Tree Nat} (h : rank t≤rank u) : t ≼ u := by
  induction t generalizing u with
  | leaf => trivial
  | node f ih =>
    cases u with
    | leaf =>
      have e : rank (f 0)+1 ≤ rank (.node f) := Ordinal.le_iSup (fun i=>rank (f i)+1) 0
      change rank (.node f)≤0 at h
      have z := le_trans e h
      exact False.elim ((not_le_of_gt (lt_of_le_of_lt (show (0:Ordinal)≤rank (f 0) from bot_le) (lt_add_one _))) z)
    | node g =>
      intro i
      by_contra! no
      have bound (j : Nat) : rank (g j)+1≤rank (f i) := by
        apply Order.add_one_le_iff.mpr
        by_contra! e
        exact no j (ih i e)
      have e : rank (.node g)≤rank (f i) := Ordinal.iSup_le bound
      have a : rank (f i)+1≤rank (.node f) := Ordinal.le_iSup (fun i=>rank (f i)+1) i
      exact (not_le_of_gt (lt_add_one _)) (le_trans a (le_trans h e))

theorem rankEarlier {t u : Tree Nat} (h : Earlier t u) : rank t<rank u := by
  by_contra! e; exact h (rankReflect e)

theorem rankSup (f : Nat→Tree Nat) (nonzero : f 0≠.leaf) :
    rank (Aperture.sup f)=⨆ d, rank (f d) := by
  apply le_antisymm
  · change (⨆ n, rank (Aperture.root (f (decode n).1) (decode n).2)+1)≤ _
    apply Ordinal.iSup_le
    intro n
    cases e : f (decode n).1 with
    | leaf =>
      simp only [Aperture.root,rank,zero_add]
      cases p : f 0 with
      | leaf => exact False.elim (nonzero p)
      | node h =>
        have z : (1:Ordinal)≤rank (h 0)+1 := by simp
        exact le_trans z (le_trans (Ordinal.le_iSup (fun i=>rank (h i)+1) 0)
          (by have b := Ordinal.le_iSup (fun d=>rank (f d)) 0; rw [p] at b; exact b))
    | node k =>
      exact le_trans (Ordinal.le_iSup (fun i=>rank (k i)+1) (decode n).2)
        (by have b := Ordinal.le_iSup (fun d=>rank (f d)) (decode n).1; rw [e] at b; exact b)
  · apply Ordinal.iSup_le
    intro d
    exact mono (Aperture.member f d)

theorem graphRank (t : Tree Nat) :
    sourceOrdinalRank NativeGraphSource.source t=rank t := by
  induction t with
  | leaf => exact (sourceOrdinalSpec NativeGraphSource.source).1 _ rfl
  | node f ih =>
    rw [(sourceOrdinalSpec NativeGraphSource.source).2 _ rfl]
    change (⨆ i, sourceOrdinalRank NativeGraphSource.source (f (NativeGraphSource.batchDecode i).2)+1)=_
    simp only [ih]
    change (⨆ i, rank (f (NativeGraphSource.batchDecode i).2)+1)=⨆ i,rank (f i)+1
    apply le_antisymm
    · apply Ordinal.iSup_le
      intro i
      exact Ordinal.le_iSup (fun j=>rank (f j)+1) (NativeGraphSource.batchDecode i).2
    · apply Ordinal.iSup_le
      intro i
      have e := Ordinal.le_iSup (fun j=>rank (f (NativeGraphSource.batchDecode j).2)+1) (encode i i)
      rw [NativeMarkerClassIso.decodeEq,decoded] at e
      exact e

theorem levelRank (g : Nat) : rank (level (g+2) true)=gradeNorm (g+2) := by
  have h := NativeQuery.GradeRankSelector.exactNames g
  have l := mono h.1
  have r := mono h.2
  rw [descentRank,NativeQuery.GradeRankSelector.nameNorm] at l r
  exact le_antisymm r l

theorem physicalGradeSourceNorm (g : Nat) :
    (⨆ d, sourceOrdinalRank NativeGraphSource.source (Graded.cap g d true))=gradeNorm (g+2) := by
  simp only [graphRank]
  rw [←levelRank g]
  unfold level
  rw [Nat.add_sub_cancel]
  exact (rankSup (fun d=>Graded.cap g d true) (Graded.nonzero g true)).symm

theorem physicalSourceStrict (g d : Nat) :
    sourceOrdinalRank NativeGraphSource.source (Graded.cap g d true)<gradeNorm (g+2) := by
  rw [graphRank,←levelRank g]
  exact rankEarlier (by simpa using (Aperture.Levels.Zero.properCap (k:=g+2) (by omega) d true))

theorem physicalChartGradeNorm (g : Nat) :
    (⨆ d, rootRank NativeGraphSource.source (Graded.cap g d true))=gradeNorm (g+2) := by
  apply le_antisymm
  · apply Ordinal.iSup_le
    intro d
    obtain ⟨a,q,_,hq,e⟩ := (NativeQuery.GradeRankSelector.exactSpectrum g _).mp (physicalSourceStrict g d)
    have eq : rootRank NativeGraphSource.source (Graded.cap g d true)=rootRank source q := by
      rw [rootRank,rootRank,compileConcreteRank,compileConcreteRank,e]
    rw [eq]
    exact le_of_lt (gradeRootNormStrict (by omega) q hq)
  · rw [←physicalGradeSourceNorm g]
    apply Ordinal.iSup_le
    intro d
    exact le_trans (sourceLeRoot NativeGraphSource.source _) (Ordinal.le_iSup _ d)

#print axioms physicalGradeSourceNorm
#print axioms physicalChartGradeNorm
end
end NativeQuery.PhysicalChartCalibration

import LocalMasterSelector
import Mathlib.Data.List.NodupEquivFin
import NativeExactRankSelector
import TreeOrdinalInterpretation

namespace NativeQuery.LocalMasterSelector
open FiniteOrderAnalysis Aperture Aperture.Levels Aperture.Bridge Aperture.Batch
open NativeLongAsk.HistoricalQuietGraph NativeConcreteOrdinal NativeCalibration
open NativeLongAsk NativeLazyReceipt
open NativeQuery.NativeReaderClosedness NativeQuery.NativeSourceReceiptExact
open NativeQuery.TreeOrdinalInterpretation FiniteOrderAnalysis.MasterGradePositions
open Ordinal
noncomputable section

def searchedPresent (a : Nat) : Present (gradeOf a+2) :=
  present (selectProof a) (order (cutPresent a)) (by
    rw [selectProofCode,←cutCodeEq]; exact represents _)
theorem searchedRelation (a : Nat) :
    presentRelation (searchedPresent a)=(order (cutPresent a)).lt := by
  funext x y
  change (test (selectProof a).code x y=1)=(test (cutPresent a).code x y=1)
  rw [selectProofCode,cutCodeEq]

theorem cutOrdinalType (a : Nat) (ha : Good a) :
    Ordinal.type (order (cutPresent a)).lt=Ordinal.typein nameOrder.lt a := by
  have h := cutExactRank a ha
  have l := mono h.1
  have r := mono h.2
  rw [descentRank,positionRank] at l
  rw [descentRank,positionRank] at r
  exact le_antisymm l r

theorem selectedInfiniteExactRank (a : Nat) (ha : Good a) :
    ∃ q : State, Silent (selectInfinite a).term q.val ∧ GradeRoot (gradeOf a+2) q ∧
      sourceOrdinalRank source q=Ordinal.typein nameOrder.lt a := by
  let i := searchedPresent a
  let t := (selectInfinite a).term
  have hc := readerClosed (selectProof a)
  have hacc := typedAcc (by omega : 2≤gradeOf a+2) t CN hc.1 hc.2
  obtain ⟨q,hq⟩ := normalize t hacc
  refine ⟨q,hq,⟨t,CN,hc.1,hc.2,silentLiteralTrace hq⟩,?_⟩
  have e := exactProofReaderSourceRank i q hq
  have eq : Ordinal.type (presentRelation i)=Ordinal.type (order (cutPresent a)).lt := by
    apply Ordinal.type_eq.mpr
    refine ⟨⟨Equiv.refl Nat,?_⟩⟩
    intro x y
    change ((order (cutPresent a)).lt x y) ↔ presentRelation i x y
    rw [show presentRelation i=(order (cutPresent a)).lt from searchedRelation a]
  exact e.trans (eq.trans (cutOrdinalType a ha))

theorem finiteNameRank (a : Nat) (ha : ¬Good a) :
    Ordinal.typein nameOrder.lt a=(badCount a:Ordinal) := by
  let l := (List.range a).filter fun x => decide (Aperture.Code.unary goodCode x=0)
  have hn : l.Nodup := (List.nodup_range).filter _
  let e : Fin l.length ≃ { x // nameOrder.lt x a } :=
    (List.Nodup.getEquiv l hn).trans (Equiv.subtypeEquivRight (fun x=>by
      rw [badBelow a ha]
      simp [l,List.mem_filter,List.mem_range,and_comm]))
  apply Ordinal.card_eq_nat.mp
  rw [Ordinal.card_typein,←Cardinal.mk_congr e,Cardinal.mk_fin]
  rfl

theorem selectedFiniteExactRank (a : Nat) (ha : ¬Good a) :
    ∃ q : State, Silent (NativeQuery.NativeFiniteReader.script 0 (badCount a)).term q.val ∧ GradeRoot 2 q ∧
      sourceOrdinalRank source q=Ordinal.typein nameOrder.lt a := by
  let q := NativeQuery.NativeFiniteReader.finiteRoot 0 (badCount a)
  refine ⟨q,?_, NativeQuery.NativeFiniteReader.finiteRootGrade 0 _,?_⟩
  · rw [NativeQuery.NativeFiniteReader.scriptTerm]
    change Silent (NativeQuery.NativeFiniteReader.raw (badCount a)) (NativeQuery.NativeFiniteReader.finiteRoot 0 (badCount a)).val
    rw [NativeQuery.NativeFiniteReader.finiteRoot_val]; exact .refl _
  · rw [NativeQuery.NativeFiniteReader.finiteRootRank,finiteNameRank a ha]

def selectTerm (a : Nat) : Term :=
  if Good a then (selectInfinite a).term
  else (NativeQuery.NativeFiniteReader.script 0 (badCount a)).term

def selectGrade (a : Nat) : Nat := if Good a then gradeOf a else 0
theorem selectTermExact (a : Nat) :
    ∃ q : State, Silent (selectTerm a) q.val ∧ GradeRoot (selectGrade a+2) q ∧
      sourceOrdinalRank source q=Ordinal.typein nameOrder.lt a := by
  unfold selectTerm selectGrade
  by_cases h : Good a
  · rw [ite_eq_left h,ite_eq_left h]
    exact selectedInfiniteExactRank a h
  · rw [ite_eq_right h,ite_eq_right h]
    exact selectedFiniteExactRank a h

def unionCeiling : Ordinal.{0} := ⨆ g : Nat,gradeNorm (g+2)
theorem nameNorm : Ordinal.type nameOrder.lt=unionCeiling := by
  apply le_antisymm
  · by_contra! h
    obtain ⟨a,ha⟩ := Ordinal.typein_surj nameOrder.lt h
    obtain ⟨q,_,hg,e⟩ := selectTermExact a
    let g := selectGrade a
    rw [ha] at e
    have b := lt_of_le_of_lt (sourceLeRoot source q) (gradeRootNormStrict (by omega) q hg)
    rw [e] at b
    exact (not_lt_of_ge (Ordinal.le_iSup (fun g : Nat=>gradeNorm (g+2)) g)) b
  · apply Ordinal.iSup_le
    intro g
    unfold gradeNorm
    apply Ordinal.iSup_le
    intro i
    have a : Aperture.Levels.level (g+2) true ≼ Aperture.Levels.horizon true := by
      cases g with
      | zero => exact Aperture.Tree.trans (Aperture.Levels.Zero.strictTwo true true).le (Aperture.Levels.atLevel (by omega) true)
      | succ g => exact Aperture.Levels.atLevel (by omega) true
    have b := (Aperture.Levels.Zero.strict (k:=g+2) (by omega) true _).mp
      (Aperture.Tree.trans a exactNames.2) i
    have r := mono b
    rw [descentRank,descentRank] at r
    exact r

theorem exactSpectrum (b : Ordinal.{0}) :
    b<unionCeiling ↔ ∃ a : Nat, ∃ q : State,
      Silent (selectTerm a) q.val ∧ GradeRoot (selectGrade a+2) q ∧ sourceOrdinalRank source q=b := by
  constructor
  · intro h
    rw [←nameNorm] at h
    obtain ⟨a,ha⟩ := Ordinal.typein_surj nameOrder.lt h
    obtain ⟨q,hq,hg,hr⟩ := selectTermExact a
    exact ⟨a,q,hq,hg,hr.trans ha⟩
  · rintro ⟨a,q,_,hq,e⟩
    let g := selectGrade a
    rw [←e]
    exact lt_of_lt_of_le (lt_of_le_of_lt (sourceLeRoot source q) (gradeRootNormStrict (by omega) q hq))
      (Ordinal.le_iSup (fun g : Nat => gradeNorm (g+2)) g)

#print axioms cutOrdinalType
#print axioms selectedInfiniteExactRank
#print axioms finiteNameRank
#print axioms selectTermExact
#print axioms nameNorm
#print axioms exactSpectrum
end
end NativeQuery.LocalMasterSelector


import ParameterFreeReadersCoding.BuchholzEnumeration
import OrdinalAnalysisMathlib.ReadingRanks

namespace ParameterFreeReaders.Buchholz
open Aperture.Bridge Aperture.Code

def presentationRelation (m k : Nat) (x y : Nat) : Prop :=
  test (presentationPR m k) x y=1

instance presentationDecidable (m k : Nat) : DecidableRel (presentationRelation m k) :=
  fun _ _ => inferInstanceAs (Decidable (_ = _))

theorem presentationWellOrder (m k : Nat) (hm : 0<m) (hk : 0<k) :
    IsWellOrder Nat (presentationRelation m k) where
  trichotomous a b ha hb := by
    rcases presentationLinear m k hk a b with h|h|h
    · exact False.elim (ha h)
    · exact h
    · exact False.elim (hb h)
  wf := presentationWF m k hm hk

theorem repeatOrder {n q : Nat} (h : n<q) : LT (repeatOne n) (repeatOne q) := by
  induction n generalizing q with
  | zero =>
    cases q with
    | zero => omega
    | succ q => exact .zero
  | succ n ih =>
    cases q with
    | zero => omega
    | succ q => exact .tail (ih (by omega))

def repeatIndex (m k n : Nat) : Nat := count (cutValidPR m k) (code (repeatOne n))

theorem repeatIndexOrder (m k : Nat) (hk : 0<k) {n q : Nat} (h : n<q) :
    presentationRelation m k (repeatIndex m k n) (repeatIndex m k q) := by
  unfold presentationRelation
  rw [presentationExact]
  unfold repeatIndex
  rw [enumSurj m k _ hk (by rw [uncode_code]; exact ⟨repeatLegal n,repeatBelow m k n hk⟩),
      enumSurj m k _ hk (by rw [uncode_code]; exact ⟨repeatLegal q,repeatBelow m k q hk⟩),
      uncode_code,uncode_code]
  exact repeatOrder h

theorem presentationInfinite (m k : Nat) (hm : 0<m) (hk : 0<k) :
    let := presentationWellOrder m k hm hk
    Ordinal.omega0 ≤ Ordinal.type (presentationRelation m k) := by
  let := presentationWellOrder m k hm hk
  rw [← Ordinal.type_nat_lt]
  let : Std.Asymm (presentationRelation m k) := ⟨fun a b hab hba =>
    presentationIrrefl m k a (presentationTrans m k hab hba)⟩
  exact (RelEmbedding.ofMonotone (r := (· < ·)) (s := presentationRelation m k)
    (repeatIndex m k) (fun _ _ h => repeatIndexOrder m k hk h)).ordinal_type_le

/-- Exact rank of the abstract chronological first-failure strategy
on the actual primitive-recursive finite Buchholz cut presentation.
This does not assert that a compiled typed reader implements that
strategy; that is the separate chronological compilation theorem. -/
theorem chronologicalCutRank (m k : Nat) (hm : 0<m) (hk : 0<k) :
    let := presentationWellOrder m k hm hk
    let : WellFounded ((OrdinalAnalysis.Chronological.problem (presentationRelation m k)).step
      (OrdinalAnalysis.Chronological.strategy (presentationRelation m k))) :=
      OrdinalAnalysis.ReadingAdversary.correct_wf
      (OrdinalAnalysis.Chronological.correct (presentationRelation m k) IsWellOrder.wf)
    WellFounded.rank ((OrdinalAnalysis.Chronological.problem (presentationRelation m k)).step
      (OrdinalAnalysis.Chronological.strategy (presentationRelation m k))) [] =
      Ordinal.type (presentationRelation m k) := by
  let := presentationWellOrder m k hm hk
  exact OrdinalAnalysisMathlib.ReadingRanks.chronological _ (presentationInfinite m k hm hk)

#print axioms presentationInfinite
#print axioms chronologicalCutRank

end ParameterFreeReaders.Buchholz


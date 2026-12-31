import NativeExactReaderRank
import GradeRankSelector
import TreeOrdinalInterpretation
import NativeFiniteReaderRank

/-! Exact-rank selector using the separately specified operational
grade name order. The *native reader's* rank theorem is independent
of that name order; this adapter only chooses a certified cut and
compiles the selected proof before execution. -/
namespace NativeQuery.GradeRankSelector
open Aperture Aperture.Levels Aperture.Bridge Aperture.Batch
open NativeLongAsk.HistoricalQuietGraph NativeConcreteOrdinal
open NativeLongAsk NativeLazyReceipt
open NativeQuery.NativeReaderClosedness NativeQuery.NativeSourceReceiptExact
open Ordinal
noncomputable section

instance nameOrderWO (g : Nat) : IsWellOrder Nat (nameOrder g).lt where
  wf := (nameOrder g).wf
  trichotomous a b h k := by
    rcases (nameOrder g).total a b with e|e|e
    · exact e
    · exact False.elim (h e)
    · exact False.elim (k e)

instance cutNameOrderWO (g a : Nat) : IsWellOrder Nat (order (nameCutPresent g a)).lt :=
  presentWO (nameCutPresent g a)

def searchedPresent (g a : Nat) : Present (g+2) :=
  present (selectProof g a) (order (nameCutPresent g a)) (by
    rw [selectProofCode,←nameCutCodeEq]
    exact represents _)

theorem searchedRelation (g a : Nat) :
    presentRelation (searchedPresent g a) = (order (nameCutPresent g a)).lt := by
  funext x y
  change (test (selectProof g a).code x y=1) = (test (nameCutPresent g a).code x y=1)
  rw [selectProofCode,nameCutCodeEq]

/-- The two explicit embeddings prove equality of concrete order
types; no rank-tree quotient or unproved reflection is needed. -/
theorem cutOrdinalType (g a : Nat) (ha : (decode a).1≠0) :
    Ordinal.type (order (nameCutPresent g a)).lt=Ordinal.typein (nameOrder g).lt a := by
  let r := (order (nameCutPresent g a)).lt
  let s := (nameOrder g).lt
  have : IsWellOrder Nat r := presentWO (nameCutPresent g a)
  have : IsWellOrder Nat s := nameOrderWO g
  let forward : RelEmbedding r (Subrel s (s · a)) :=
    RelEmbedding.ofMonotone (fun x=>⟨cutForward g a x,cutForwardBelow ha⟩)
      (fun x y h=>cutForwardMono g a h)
  let back : RelEmbedding (Subrel s (s · a)) r :=
    RelEmbedding.ofMonotone Subtype.val (fun x y h=>cutBackwardMono h y.property)
  change Ordinal.type r = Ordinal.typein s a
  rw [←Ordinal.type_subrel s a]
  exact le_antisymm forward.ordinal_type_le back.ordinal_type_le

theorem selectedInfiniteExactRank (g a : Nat) (ha : (decode a).1≠0) :
    ∃ q : State, Silent (selectInfinite g a).term q.val ∧ GradeRoot (g+2) q ∧
      sourceOrdinalRank source q=Ordinal.typein (nameOrder g).lt a := by
  let i := searchedPresent g a
  let t := (selectInfinite g a).term
  have hc := readerClosed (selectProof g a)
  have hacc := typedAcc (by omega : 2≤g+2) t CN hc.1 hc.2
  obtain ⟨q,hq⟩ := normalize t hacc
  refine ⟨q,hq,⟨t,CN,hc.1,hc.2,silentLiteralTrace hq⟩,?_⟩
  have e := exactProofReaderSourceRank i q hq
  have eq : Ordinal.type (presentRelation i)=Ordinal.type (order (nameCutPresent g a)).lt := by
    apply Ordinal.type_eq.mpr
    refine ⟨⟨Equiv.refl Nat,?_⟩⟩
    intro x y
    change ((order (nameCutPresent g a)).lt x y) ↔ presentRelation i x y
    rw [show presentRelation i=(order (nameCutPresent g a)).lt from searchedRelation g a]
  exact e.trans (eq.trans (cutOrdinalType g a ha))

theorem finiteNameRank (g n : Nat) :
    Ordinal.typein (nameOrder g).lt (encode 0 n)=(n:Ordinal) := by
  let r := (nameOrder g).lt
  have h (x : Nat) : r x (encode 0 n) ↔ (decode x).1=0 ∧ (decode x).2<n := by
    change nameLt g x (encode 0 n) ↔ _
    simp [nameLt,decoded,block,natOrder]
  let f : RelEmbedding ((·<·) : Fin n→Fin n→Prop) (Subrel r (r · (encode 0 n))) :=
    RelEmbedding.ofMonotone (fun x=>⟨encode 0 x,(h _).2 (by simp [decoded,x.isLt])⟩)
      (fun x y hxy=>by
        change nameLt g (encode 0 x) (encode 0 y)
        simp [nameLt,decoded,block,natOrder]
        exact hxy)
  let b : RelEmbedding (Subrel r (r · (encode 0 n))) ((·<·) : Fin n→Fin n→Prop) :=
    RelEmbedding.ofMonotone (fun x=>⟨(decode x.val).2,((h _).1 x.property).2⟩)
      (fun x y hxy=>by
        have hx := ((h _).1 x.property).1
        have hy := ((h _).1 y.property).1
        change nameLt g x.val y.val at hxy
        simpa [nameLt,hx,hy,block,natOrder] using hxy)
  rw [←Ordinal.type_subrel r (encode 0 n),←Ordinal.type_fin n]
  exact le_antisymm b.ordinal_type_le f.ordinal_type_le

theorem selectedFiniteExactRank (g n : Nat) :
    ∃ q : State, Silent (NativeQuery.NativeFiniteReader.script g n).term q.val ∧ GradeRoot (g+2) q ∧
      sourceOrdinalRank source q=Ordinal.typein (nameOrder g).lt (encode 0 n) := by
  let q := NativeQuery.NativeFiniteReader.finiteRoot g n
  refine ⟨q,?_, NativeQuery.NativeFiniteReader.finiteRootGrade g n,?_⟩
  · rw [NativeQuery.NativeFiniteReader.scriptTerm]
    change Silent (NativeQuery.NativeFiniteReader.raw n) (NativeQuery.NativeFiniteReader.finiteRoot g n).val
    rw [NativeQuery.NativeFiniteReader.finiteRoot_val]; exact .refl _
  · rw [NativeQuery.NativeFiniteReader.finiteRootRank,finiteNameRank]

theorem nameNorm (g : Nat) : Ordinal.type (nameOrder g).lt=gradeNorm (g+2) := by
  apply le_antisymm
  · by_contra! h
    obtain ⟨a,ha⟩ := Ordinal.typein_surj (nameOrder g).lt h
    by_cases z : (decode a).1=0
    · have ea : a=encode 0 (decode a).2 := by rw [←z,encoded]
      obtain ⟨q,_,hq,e⟩ := selectedFiniteExactRank g (decode a).2
      rw [←ea,ha] at e
      have b := lt_of_le_of_lt (NativeCalibration.sourceLeRoot source q) (gradeRootNormStrict (by omega) q hq)
      rw [e] at b
      exact (lt_irrefl _) b
    · obtain ⟨q,_,hq,e⟩ := selectedInfiniteExactRank g a z
      rw [ha] at e
      have b := lt_of_le_of_lt (NativeCalibration.sourceLeRoot source q) (gradeRootNormStrict (by omega) q hq)
      rw [e] at b
      exact (lt_irrefl _) b
  · unfold gradeNorm
    apply Ordinal.iSup_le
    intro i
    have b := (Aperture.Levels.Zero.strict (k:=g+2) (by omega) true _).mp (exactNames g).2 i
    have r := NativeQuery.TreeOrdinalInterpretation.mono b
    rw [NativeQuery.TreeOrdinalInterpretation.descentRank,NativeQuery.TreeOrdinalInterpretation.descentRank] at r
    exact r

def selectTerm (g a : Nat) : Term :=
  if (decode a).1=0 then (NativeQuery.NativeFiniteReader.script g (decode a).2).term
  else (selectInfinite g a).term

theorem selectTermExact (g a : Nat) :
    ∃ q : State, Silent (selectTerm g a) q.val ∧ GradeRoot (g+2) q ∧
      sourceOrdinalRank source q=Ordinal.typein (nameOrder g).lt a := by
  unfold selectTerm
  split
  · rename_i h
    have ea : a=encode 0 (decode a).2 := by rw [←h,encoded]
    rw [ea] at ⊢
    simp only [decoded]
    exact selectedFiniteExactRank g (decode a).2
  · exact selectedInfiniteExactRank g a ‹_›

theorem exactSpectrum (g : Nat) (b : Ordinal.{0}) :
    b<gradeNorm (g+2) ↔ ∃ a : Nat, ∃ q : State,
      Silent (selectTerm g a) q.val ∧ GradeRoot (g+2) q ∧ sourceOrdinalRank source q=b := by
  constructor
  · intro h
    rw [←nameNorm] at h
    obtain ⟨a,ha⟩ := Ordinal.typein_surj (nameOrder g).lt h
    obtain ⟨q,hq,hg,hr⟩ := selectTermExact g a
    exact ⟨a,q,hq,hg,hr.trans ha⟩
  · rintro ⟨a,q,_,hq,e⟩
    rw [←e]
    exact lt_of_le_of_lt (NativeCalibration.sourceLeRoot source q) (gradeRootNormStrict (by omega) q hq)

#print axioms finiteNameRank
#print axioms nameNorm
#print axioms selectTermExact
#print axioms exactSpectrum
#print axioms searchedRelation
#print axioms cutOrdinalType
#print axioms selectedInfiniteExactRank
end
end NativeQuery.GradeRankSelector

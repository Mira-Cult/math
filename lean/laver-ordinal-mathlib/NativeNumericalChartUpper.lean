import NativeMarkerClassIso
import NativeCalibration

/-! The exact receipt isomorphism embeds the whole concrete chart
quotient into the literal padded primitive-recursive comparator.
It also provides an ordinary host well-foundedness proof of that
comparator, separately from a formal derivation in arithmetic. -/
open NativeMarkerClassIso NativeLazyReceipt NativeLazyReceipt.Semantic NativeFiniteActorLD
open NativeOrderAssembly Aperture Aperture.MarkerAddress Aperture.Code Aperture.Bridge
open NativeConcreteOrdinal NativeCalibration Ordinal
open scoped Ordinal
noncomputable section
namespace NativeNumericalChartUpper

def numericalRelation (M : Interface) (n : Nat) : Nat → Nat → Prop :=
  fun a b => test (beforeCodePR M n) a b=1

theorem relationExact (M : Interface) (n a b : Nat) :
    numericalRelation M n a b ↔ beforeCode M n a b=true := by
  rw [numericalRelation,beforeCodeExact]
  cases beforeCode M n a b <;> simp

theorem literalChartEmbedding {S : Type} {M : Interface} {G : SourceGraph S}
    {code : S→Nat} (E : ExactSourceReceipts M G code) (q : S) :
    Nonempty (RelEmbedding
      (classLt (Compile.compute G q CompileCanary.seed).board.good
        (allCompiledStair G q))
      (numericalRelation M (code q))) := by
  obtain ⟨F⟩ := exactSourceNumericalClassIso E q
  let K := F.symm
  refine ⟨⟨⟨fun a => (K.f a).val,?_⟩,?_⟩⟩
  · intro a b e
    exact K.inj (Subtype.ext e)
  · intro a b
    rw [relationExact]
    exact K.order a b

theorem literalChartBound {S : Type} {M : Interface} {G : SourceGraph S}
    {code : S→Nat} (E : ExactSourceReceipts M G code) (q : S)
    [IsWellOrder Nat (numericalRelation M (code q))] :
    chartType (Compile.compute G q CompileCanary.seed).board.good
      (allCompiledStair G q) ≤ Ordinal.type (numericalRelation M (code q)) := by
  obtain ⟨e⟩ := literalChartEmbedding E q
  exact chartBoundOfEmbedding G q _ e

theorem literalNumericalWF {S : Type} {M : Interface} {G : SourceGraph S}
    {code : S→Nat} (E : ExactSourceReceipts M G code) (q : S) :
    WellFounded (numericalRelation M (code q)) := by
  obtain ⟨F⟩ := exactSourceNumericalClassIso E q
  let H := (Compile.compute G q CompileCanary.seed).board.good
  let P := allCompiledStair G q
  let f : Nat→Ordinal.{0} := fun n =>
    if hv : validCode M (code q) n=true then
      ω + classPosition H P (F.f ⟨n,hv⟩)
    else (n : Ordinal)
  apply Subrelation.wf _ (InvImage.wf f Ordinal.lt_wf)
  intro a b h
  rw [relationExact] at h
  change f a < f b
  by_cases ha : validCode M (code q) a=true <;>
    by_cases hb : validCode M (code q) b=true
  · simp only [f,dite_eq_left ha,dite_eq_left hb]
    have o := (F.order ⟨a,ha⟩ ⟨b,hb⟩).2 h
    exact add_lt_add_right ((Ordinal.typein_lt_typein _).2 o) _
  · simp [beforeCode,ha,hb] at h
  · simp only [f,dite_eq_right ha,dite_eq_left hb]
    apply lt_of_lt_of_le (Ordinal.natCast_lt_omega0 a)
    simpa only [add_zero] using
      add_le_add (le_refl (ω : Ordinal)) (show 0≤classPosition H P (F.f ⟨b,hb⟩) from zero_le)
  · simp [beforeCode,ha,hb] at h
    simpa only [f,dite_eq_right ha,dite_eq_right hb,Nat.cast_lt] using h


theorem literalNumericalWO {S : Type} {M : Interface} {G : SourceGraph S}
    {code : S→Nat} (E : ExactSourceReceipts M G code) (q : S) :
    IsWellOrder Nat (numericalRelation M (code q)) where
  wf := literalNumericalWF E q
  trichotomous a b h k := by
    rcases beforeCode_linear M (code q) a b with e|e|e
    · exact e
    · exact False.elim (h ((relationExact M (code q) a b).2 e))
    · exact False.elim (k ((relationExact M (code q) b a).2 e))

theorem literalRootStrictBound {S : Type} {M : Interface} {G : SourceGraph S}
    {code : S→Nat} (E : ExactSourceReceipts M G code) (q : S) :
    let : IsWellOrder Nat (numericalRelation M (code q)) := literalNumericalWO E q
    rootRank G q < Ordinal.type (numericalRelation M (code q)) := by
  let _ := literalNumericalWO E q
  exact lt_of_lt_of_le (rootRankLTChart G q) (literalChartBound E q)

#print axioms literalNumericalWO
#print axioms literalRootStrictBound

#print axioms relationExact
#print axioms literalChartEmbedding
#print axioms literalChartBound
#print axioms literalNumericalWF
end NativeNumericalChartUpper

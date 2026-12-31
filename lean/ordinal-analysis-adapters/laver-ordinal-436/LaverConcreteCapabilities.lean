import OrdinalAnalysis.Notation
import NativeConcreteOrdinal
import NativePathOrderIso

/-! Capability dictionaries for ordinary ordinal ranks of the native charts.
The proofs of these operations live in their respective libraries. -/

namespace OrdinalAnalysisAdapters.LaverConcrete
open OrdinalAnalysis NativeConcreteOrdinal
open NativeLazyReceipt NativeLazyReceipt.Semantic NativeFiniteActorLD NativeOrderAssembly

theorem rankRecursion {M : Carrier} (G : Good M) (P : LocalStair G) :
    Capability.Calibration.RankRecursion
      (fun t s : Paired M => Step M t.val s.val)
      (· ≤ ·) (· + 1) (gameOrdinalRank G) := by
  constructor
  intro q upper
  rw [gameRankIsPosition G P q, actorPositionRec G P q]
  constructor
  · intro h t ht
    rw [gameRankIsPosition G P t]
    exact le_trans (Ordinal.le_iSup
      (fun p : {p : Paired M // Step M p.val q.val} =>
        classPosition G P (rankMk G P p.val) + 1) ⟨t, ht⟩) h
  · intro h
    apply Ordinal.iSup_le
    intro p
    rw [← gameRankIsPosition G P p.val]
    exact h p.val p.property

theorem exactRankMap {M : Carrier} (G : Good M) (P : LocalStair G) :
    Capability.Calibration.ExactRankMap (· ≤ ·)
      (gameOrdinalRank G) (classPosition G P) (rankMk G P) := by
  constructor
  intro a
  rw [gameRankIsPosition G P a]
  exact ⟨le_rfl, le_rfl⟩

theorem cutExhaustion {M : Carrier} (G : Good M) (P : LocalStair G) :
    CutExhaustion (· < ·) (· = ·) (classPosition G P) (chartType G P) := by
  constructor
  intro r
  constructor
  · intro h
    obtain ⟨a, ha⟩ := Ordinal.typein_surj (classLt G P) h
    exact ⟨a, ha.symm⟩
  · rintro ⟨a, rfl⟩
    exact Ordinal.typein_lt_type (classLt G P) a

def totalOrder {A : Type} (r : A → A → Prop) : Order A := ⟨fun _ => True, r⟩

noncomputable def orderIso {A B : Type} {r : A → A → Prop} {s : B → B → Prop}
    (I : Iso r s) :
    Capability.Notation.OrderIsomorphism (totalOrder r) (totalOrder s) where
  forward := {
    embed := fun a => ⟨I.f a.val, trivial⟩
    injective := fun a b h => Subtype.ext (I.inj (congrArg Subtype.val h))
    exact := fun a b => I.order a.val b.val }
  inverse := fun b => ⟨Classical.choose (I.surj b.val), trivial⟩
  leftInverse := by
    intro a
    apply Subtype.ext
    apply I.inj
    exact Classical.choose_spec (I.surj (I.f a.val))
  rightInverse := by
    intro b
    apply Subtype.ext
    exact Classical.choose_spec (I.surj b.val)

noncomputable def chartHistoryIso {S : Type} (G : SourceGraph S) (q : S) :
    Capability.Notation.OrderIsomorphism
      (totalOrder (sumLt (sumLt unitLt unitLt) (pathLt G q)))
      (totalOrder (classLt (Compile.compute G q CompileCanary.seed).board.good
        (allCompiledStair G q))) :=
  orderIso (Classical.choice (compileSeedPathIso G q))

#print axioms rankRecursion
#print axioms exactRankMap
#print axioms cutExhaustion
#print axioms chartHistoryIso
end OrdinalAnalysisAdapters.LaverConcrete

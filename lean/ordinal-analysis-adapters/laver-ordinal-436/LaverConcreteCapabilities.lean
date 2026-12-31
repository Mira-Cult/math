import OrdinalAnalysis.Capability.Notation
import OrdinalAnalysis.Capability.Calibration
import OrdinalAnalysis.Capability.Reduction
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

/-- Actual native class order, with no restriction on the good carrier. -/
theorem classIrrefl {M : Carrier} (G : Good M) (P : LocalStair G) :
    Capability.Notation.OrderIrreflexive (totalOrder (classLt G P)) :=
  fun a _ => classLTIrrefl G P a

theorem classTrans {M : Carrier} (G : Good M) (P : LocalStair G) :
    Capability.Notation.OrderTransitive (totalOrder (classLt G P)) :=
  fun a b c _ _ _ => classLTTrans G P a b c

theorem classComparable {M : Carrier} (G : Good M) (P : LocalStair G) :
    Capability.Notation.OrderComparable (totalOrder (classLt G P)) := by
  intro a b _ _
  rcases classLTTri G P a b with h | h | h
  · exact Or.inr (Or.inl h)
  · exact Or.inl h
  · exact Or.inr (Or.inr h)

/-- The descent quote is the actual intrinsic rank class, not a
    manufactured ordinal labelling. -/
def chartDescent {M : Carrier} (G : Good M) (P : LocalStair G) :
    DescentSpec (fun _ : Paired M => True)
      (fun t s : Paired M => Step M t.val s.val) (totalOrder (classLt G P)) where
  quote := rankMk G P
  legal := fun _ _ => trivial
  strict := fun s t _ _ h => gameStepStrict G P s t h

theorem chartRootAccessibility {M : Carrier} (G : Good M) (q : Paired M) :
    Capability.Reduction.RootedAccessibility (fun t s : Paired M => Step M t.val s.val) q :=
  ⟨(InvImage.wf (fun x : Paired M => x.val) G.wf).apply q⟩

theorem rankUpper {M : Carrier} (G : Good M) (P : LocalStair G) :
    Capability.Calibration.PointwiseRankUpper (· ≤ ·)
      (gameOrdinalRank G) (classPosition G P) (rankMk G P) :=
  Capability.Calibration.upper_ofExactRankMap (exactRankMap G P)

theorem rankLower {M : Carrier} (G : Good M) (P : LocalStair G) :
    Capability.Calibration.PointwiseRankLower (· ≤ ·)
      (gameOrdinalRank G) (classPosition G P) (rankMk G P) :=
  Capability.Calibration.lower_ofExactRankMap (exactRankMap G P)

noncomputable def chartHistoryEmbedding {S : Type} (G : SourceGraph S) (q : S) :=
  (chartHistoryIso G q).forward

noncomputable def chartHistoryCofinal {S : Type} (G : SourceGraph S) (q : S) :
    CofinalEmbedding
      (totalOrder (sumLt (sumLt unitLt unitLt) (pathLt G q))).lt
      (totalOrder (classLt (Compile.compute G q CompileCanary.seed).board.good
        (allCompiledStair G q))).lt where
  strictEmbedding := chartHistoryEmbedding G q
  cofinal := fun b => ⟨(chartHistoryIso G q).inverse b, Or.inl ((chartHistoryIso G q).rightInverse b).symm⟩

theorem chartHistoryInjective {S : Type} (G : SourceGraph S) (q : S) :
    Capability.Notation.MapInjective (chartHistoryEmbedding G q).embed :=
  Capability.Notation.injective_ofStrictEmbedding (chartHistoryEmbedding G q)

theorem chartHistoryPreserved {S : Type} (G : SourceGraph S) (q : S) :
    Capability.Notation.ComparisonPreserved
      (totalOrder (sumLt (sumLt unitLt unitLt) (pathLt G q))).lt
      (totalOrder (classLt (Compile.compute G q CompileCanary.seed).board.good (allCompiledStair G q))).lt (chartHistoryEmbedding G q).embed :=
  Capability.Notation.preservation_ofStrictEmbedding (chartHistoryEmbedding G q)

theorem chartHistoryReflected {S : Type} (G : SourceGraph S) (q : S) :
    Capability.Notation.ComparisonReflected
      (totalOrder (sumLt (sumLt unitLt unitLt) (pathLt G q))).lt
      (totalOrder (classLt (Compile.compute G q CompileCanary.seed).board.good (allCompiledStair G q))).lt (chartHistoryEmbedding G q).embed :=
  Capability.Notation.reflection_ofStrictEmbedding (chartHistoryEmbedding G q)

theorem chartHistoryMapCofinal {S : Type} (G : SourceGraph S) (q : S) :
    Capability.Notation.MapCofinal
      (totalOrder (classLt (Compile.compute G q CompileCanary.seed).board.good (allCompiledStair G q))).lt (chartHistoryEmbedding G q).embed :=
  Capability.Notation.cofinal_ofCofinalEmbedding (chartHistoryCofinal G q)

theorem chartDescentLegal {M : Carrier} (G : Good M) (P : LocalStair G) :
    Capability.Reduction.DescentLegal (fun _ : Paired M => True)
      (totalOrder (classLt G P)) (chartDescent G P).quote :=
  Capability.Reduction.legal_ofDescentSpec (chartDescent G P)

theorem chartDescentStrict {M : Carrier} (G : Good M) (P : LocalStair G) :
    Capability.Reduction.DescentStrict (fun _ : Paired M => True)
      (fun t s : Paired M => Step M t.val s.val)
      (totalOrder (classLt G P)) (chartDescent G P).quote :=
  Capability.Reduction.strict_ofDescentSpec (chartDescent G P)

noncomputable def chartHistoryCodeEmbedding {S : Type} (G : SourceGraph S) (q : S) :
    Capability.Notation.OrderEmbedding
      (totalOrder (sumLt (sumLt unitLt unitLt) (pathLt G q)))
      (totalOrder (classLt (Compile.compute G q CompileCanary.seed).board.good
        (allCompiledStair G q))) where
  map a := ((chartHistoryEmbedding G q).embed ⟨a, trivial⟩).val
  legal := fun _ _ => trivial
  injective := fun _a _b _ _ h =>
    congrArg Subtype.val ((chartHistoryEmbedding G q).injective _ _ (Subtype.ext h))
  exact := fun a b _ _ => ((chartHistoryEmbedding G q).exact ⟨a, trivial⟩ ⟨b, trivial⟩).symm

#print axioms chartDescentLegal
#print axioms chartDescentStrict
#print axioms chartHistoryCodeEmbedding

#print axioms classIrrefl
#print axioms classTrans
#print axioms classComparable
#print axioms chartDescent
#print axioms chartRootAccessibility
#print axioms rankUpper
#print axioms rankLower
#print axioms chartHistoryEmbedding
#print axioms chartHistoryCofinal
#print axioms chartHistoryInjective
#print axioms chartHistoryPreserved
#print axioms chartHistoryReflected
#print axioms chartHistoryMapCofinal

#print axioms rankRecursion
#print axioms exactRankMap
#print axioms cutExhaustion
#print axioms chartHistoryIso
end OrdinalAnalysisAdapters.LaverConcrete

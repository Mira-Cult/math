import NativeConcreteOrdinal

/-! Arithmetic-independent part of the native chart calibration.
The source rank and compiled actor rank below are actual well-founded
recursions. The remaining inputs in the arithmetic application are
typed-reader coverage and the same-grade provable order upper bound. -/

open NativeLazyReceipt NativeLazyReceipt.Semantic NativeFiniteActorLD
open NativeConcreteOrdinal Ordinal
open scoped Ordinal
noncomputable section
namespace NativeCalibration

def rootRank {S : Type} (G : SourceGraph S) (q : S) : Ordinal.{0} :=
  gameOrdinalRank (Compile.compute G q CompileCanary.seed).board.good
    (compileRootPair G q CompileCanary.seed)

theorem sourceLeRoot {S : Type} (G : SourceGraph S) (q : S) :
    sourceOrdinalRank G q ≤ rootRank G q := by
  rw [rootRank, compileConcreteRank]
  exact le_trans (Ordinal.right_le_opow _ Ordinal.one_lt_omega0) ((by simpa only [zero_add] using add_le_add (show (0:Ordinal) ≤ 1 from zero_le) (le_refl _)))

theorem rootRankLTChart {S : Type} (G : SourceGraph S) (q : S) :
    rootRank G q < chartType (Compile.compute G q CompileCanary.seed).board.good
      (allCompiledStair G q) := by
  unfold rootRank
  rw [gameRankIsPosition _ (allCompiledStair G q)]
  exact Ordinal.typein_lt_type _ _

theorem edgeRankSuccLe {S : Type} (G : SourceGraph S) {q p : S}
    (e : G.edge p q) : sourceOrdinalRank G p + 1 ≤ sourceOrdinalRank G q := by
  have h : G.active q = true := by
    cases h' : G.active q
    · exact False.elim (G.stop q h' p e)
    · rfl
  exact (sourceOrdinalLeastUpper G q h).1 ⟨⟨p,e⟩,rfl⟩

/-- A reader covers a descending numerical stream, with the last
committed numeral as its visible state. The same numeral may appear
in many reader states: no global function from numerals to states is assumed. -/
structure DescendingCoverage {S : Type} (G : SourceGraph S)
    (r : Nat → Nat → Prop) where
  holds : S → Option Nat → Prop
  step : ∀ q x y, holds q (some x) → r y x →
    ∃ p, G.edge p q ∧ holds p (some y)
  start : ∀ q y, holds q none → ∃ p, G.edge p q ∧ holds p (some y)

theorem coversPosition {S : Type} (G : SourceGraph S) (r : Nat→Nat→Prop)
    [IsWellOrder Nat r] (C : DescendingCoverage G r) (x : Nat) :
    ∀ q, C.holds q (some x) → Ordinal.typein r x ≤ sourceOrdinalRank G q := by
  induction x using (IsWellOrder.wf (r:=r)).induction with
  | h x ih =>
    intro q hq
    by_contra! bad
    obtain ⟨y,hy⟩ := Ordinal.typein_surj r (lt_trans bad (Ordinal.typein_lt_type r x))
    have hyx : r y x := (Ordinal.typein_lt_typein r).1 (hy ▸ bad)
    obtain ⟨p,e,hp⟩ := C.step q x y hq hyx
    have a := ih y hyx p hp
    rw [hy] at a
    have b := edgeRankSuccLe G e
    exact (not_lt_of_ge a) (lt_of_lt_of_le (lt_add_one _) b)

theorem coversOrder {S : Type} (G : SourceGraph S) (r : Nat→Nat→Prop)
    [IsWellOrder Nat r] (C : DescendingCoverage G r) (q : S) (hq : C.holds q none) :
    Ordinal.type r ≤ rootRank G q := by
  apply le_trans _ (sourceLeRoot G q)
  by_contra! bad
  obtain ⟨x,hx⟩ := Ordinal.typein_surj r bad
  obtain ⟨p,e,hp⟩ := C.start q x hq
  have a := coversPosition G r C x p hp
  rw [hx] at a
  exact (not_lt_of_ge a) (lt_of_lt_of_le (lt_add_one _) (edgeRankSuccLe G e))

/-- Fixed-grade supremum transfer with no clock-rank premise.
The upper hypothesis bounds each actual chart type. The lower
hypothesis covers every certified numerical order by an actual reader. -/
theorem gradeCalibration {S I : Type} (G : SourceGraph S) (P : S→Prop)
    (D : I → Ordinal.{0}) (α : Ordinal.{0})
    (norm : α = ⨆ i, D i)
    (upper : ∀ q, P q → chartType (Compile.compute G q CompileCanary.seed).board.good
      (allCompiledStair G q) ≤ α)
    (lower : ∀ i, ∃ q, P q ∧ D i ≤ rootRank G q) :
    (⨆ q : {q : S // P q}, rootRank G q.val) = α := by
  apply le_antisymm
  · apply Ordinal.iSup_le
    intro q
    exact le_trans (le_of_lt (rootRankLTChart G q.val)) (upper q.val q.property)
  · rw [norm]
    apply Ordinal.iSup_le
    intro i
    obtain ⟨q,hq,h⟩ := lower i
    exact le_trans h (Ordinal.le_iSup (fun x : {q : S // P q} => rootRank G x.val) ⟨q,hq⟩)

/-- Exact rank selection and fixed-root upper bounds also force the
ceiling to be closed under ordinal exponentiation; no supplied
ordinal arithmetic interpretation or separate norm closure is used. -/
theorem exponentClosure {S : Type} (G : SourceGraph S) (P : S→Prop)
    (α : Ordinal.{0})
    (upper : ∀ q, P q → rootRank G q < α)
    (select : ∀ ξ < α, ∃ q, P q ∧ sourceOrdinalRank G q = ξ)
    {ξ : Ordinal.{0}} (hξ : ξ < α) : ω ^ ξ < α := by
  obtain ⟨q,hq,hr⟩ := select ξ hξ
  have h := upper q hq
  rw [rootRank,compileConcreteRank,hr] at h
  exact lt_of_le_of_lt ((by simpa only [zero_add] using add_le_add (show (0:Ordinal) ≤ 1 from zero_le) (le_refl _))) h

theorem rankSpectrum {S : Type} (G : SourceGraph S) (P : S→Prop)
    (α : Ordinal.{0}) (hα : 0 < α)
    (upper : ∀ q, P q → rootRank G q < α)
    (select : ∀ ξ < α, ∃ q, P q ∧ sourceOrdinalRank G q = ξ)
    (a : Ordinal.{0}) :
    (∃ q, P q ∧ rootRank G q = a) ↔
      a = 2 ∨ ∃ ξ, 0 < ξ ∧ ξ < α ∧ a = ω ^ ξ := by
  constructor
  · rintro ⟨q,hq,rfl⟩
    have hu := upper q hq
    have hlt := lt_of_le_of_lt (sourceLeRoot G q) hu
    rw [rootRank,compileConcreteRank]
    by_cases hz : sourceOrdinalRank G q = 0
    · left; simp [hz,one_add_one_eq_two]
    · right
      have hp : 0 < sourceOrdinalRank G q := pos_iff_ne_zero.mpr hz
      exact ⟨_,hp,hlt,absorbOne hp⟩
  · rintro (rfl | ⟨ξ,hξ,hlt,rfl⟩)
    · obtain ⟨q,hq,hq0⟩ := select 0 hα
      refine ⟨q,hq,?_⟩
      rw [rootRank,compileConcreteRank,hq0]
      simp [one_add_one_eq_two]
    · obtain ⟨q,hq,hr⟩ := select ξ hlt
      exact ⟨q,hq,by rw [rootRank,compileConcreteRank,hr,absorbOne hξ]⟩


/-- The norm here is the supremum of concrete well-orders, not of a
chosen abstract rank family. The arithmetic hypothesis must identify
these indices with the actual certified presentations. -/
theorem actualOrderGradeCalibration {S I : Type} (G : SourceGraph S) (P : S→Prop)
    (D : I → Nat → Nat → Prop) (wo : ∀ i, IsWellOrder Nat (D i))
    (α : Ordinal.{0})
    (norm : α = ⨆ i, Ordinal.type (D i))
    (upper : ∀ q, P q → chartType (Compile.compute G q CompileCanary.seed).board.good
      (allCompiledStair G q) ≤ α)
    (lower : ∀ i, ∃ (C : DescendingCoverage G (D i)) (q : S), P q ∧ C.holds q none) :
    (⨆ q : {q : S // P q}, rootRank G q.val) = α := by
  apply gradeCalibration G P (fun i => Ordinal.type (D i)) α norm upper
  intro i
  obtain ⟨C,q,hq,h⟩ := lower i
  let _ := wo i
  exact ⟨q,hq,coversOrder G (D i) C q h⟩


/-- A numerical presentation need only contain the whole quotient as
an order-embedded block. The finite/numerical initial padding need
not be removed from the ambient certified order. -/
theorem chartBoundOfEmbedding {S : Type} (G : SourceGraph S) (q : S)
    (r : Nat→Nat→Prop) [IsWellOrder Nat r]
    (e : RelEmbedding (classLt (Compile.compute G q CompileCanary.seed).board.good
      (allCompiledStair G q)) r) :
    chartType (Compile.compute G q CompileCanary.seed).board.good
      (allCompiledStair G q) ≤ Ordinal.type r :=
  e.ordinal_type_le

theorem actualCertifiedGradeCalibration {S I : Type} (G : SourceGraph S) (P : S→Prop)
    (D : I → Nat → Nat → Prop) (wo : ∀ i, IsWellOrder Nat (D i))
    (α : Ordinal.{0}) (norm : α = ⨆ i, Ordinal.type (D i))
    (upper : ∀ q, P q → ∃ i, Nonempty (RelEmbedding
      (classLt (Compile.compute G q CompileCanary.seed).board.good
        (allCompiledStair G q)) (D i)))
    (lower : ∀ i, ∃ (C : DescendingCoverage G (D i)) (q : S), P q ∧ C.holds q none) :
    (⨆ q : {q : S // P q}, rootRank G q.val) = α := by
  apply actualOrderGradeCalibration G P D wo α norm _ lower
  intro q hq
  obtain ⟨i,⟨e⟩⟩ := upper q hq
  let _ := wo i
  rw [norm]
  exact le_trans (chartBoundOfEmbedding G q (D i) e)
    (Ordinal.le_iSup (fun i => Ordinal.type (D i)) i)

#print axioms chartBoundOfEmbedding
#print axioms actualCertifiedGradeCalibration

theorem allGradesCalibration {S : Type} (G : SourceGraph S) (P : Nat→S→Prop)
    (α : Nat→Ordinal.{0})
    (h : ∀ g, (⨆ q : {q : S // P g q}, rootRank G q.val) = α g) :
    (⨆ q : {q : S // ∃ g, P g q}, rootRank G q.val) = ⨆ g, α g := by
  apply le_antisymm
  · apply Ordinal.iSup_le
    intro q
    obtain ⟨g,hg⟩ := q.property
    have e := Ordinal.le_iSup (fun x : {x : S // P g x}=>rootRank G x.val) ⟨q.val,hg⟩
    rw [h g] at e
    exact le_trans e (Ordinal.le_iSup α g)
  · apply Ordinal.iSup_le
    intro g
    rw [←h g]
    apply Ordinal.iSup_le
    intro q
    exact Ordinal.le_iSup (fun x : {x : S // ∃ g,P g x}=>rootRank G x.val) ⟨q.val,⟨g,q.property⟩⟩

#print axioms actualOrderGradeCalibration
#print axioms allGradesCalibration


/-- Exact state-map compatibility suffices for equality of actual
source ranks. Injectivity and preservation of *private* transitions
are not required; the fair streams here already expose every child. -/
theorem sourceRankMap {S T : Type} (G : SourceGraph S) (H : SourceGraph T)
    (f : S→T) (act : ∀ q, H.active (f q) = G.active q)
    (next : ∀ q i, G.active q = true → H.next (f q) i = f (G.next q i))
    (q : S) : sourceOrdinalRank H (f q) = sourceOrdinalRank G q := by
  induction q using G.wf.induction with
  | h q ih =>
    cases a : G.active q
    · rw [(sourceOrdinalSpec G).1 q a,(sourceOrdinalSpec H).1 (f q) ((act q).trans a)]
    · rw [(sourceOrdinalSpec G).2 q a,(sourceOrdinalSpec H).2 (f q) ((act q).trans a)]
      change (⨆ i, sourceOrdinalRank H (H.next (f q) i)+1) =
        (⨆ i, sourceOrdinalRank G (G.next q i)+1)
      congr 1
      funext i
      rw [next q i a,ih (G.next q i) (G.step q a i)]

theorem rootRankMap {S T : Type} (G : SourceGraph S) (H : SourceGraph T)
    (f : S→T) (act : ∀ q, H.active (f q) = G.active q)
    (next : ∀ q i, G.active q = true → H.next (f q) i = f (G.next q i))
    (q : S) : rootRank H (f q) = rootRank G q := by
  rw [rootRank,rootRank,compileConcreteRank,compileConcreteRank,
    sourceRankMap G H f act next q]

#print axioms sourceRankMap
#print axioms rootRankMap

#print axioms sourceLeRoot
#print axioms coversPosition
#print axioms coversOrder
#print axioms gradeCalibration
#print axioms exponentClosure
#print axioms rankSpectrum
end NativeCalibration

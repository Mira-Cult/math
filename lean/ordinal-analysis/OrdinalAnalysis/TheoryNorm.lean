import OrdinalAnalysis.Scoped

/-!
# From an atomic supremum to the norm of a theory

Search terms · provably well-ordered numerical comparisons | order type |
initial segment | theory-level calibration | independently specified norm |
certified spectrum | singleton counterexample | source coverage

Fix the theory, comparison language and WO formula before choosing an
analysis. A certified comparison needs a derivable WO judgment as well
as the external binary and strict linearity conditions on all naturals.
There is no filter by an analysis's preferred examples.

This interface concerns norms of numerical orders on all of Nat. The
choice of comparison language and the interpretation of its WO formula
must be checked for the theory in question. No claim of invariance under
a different proof system, language or ordinal convention is implicit.
-/
set_option autoImplicit false
namespace OrdinalAnalysis.TheoryNorm
open Scoped

universe u v w

/-- An actual object judgment, with standard meaning and soundness for
the whole comparison language. The syntax and evaluator are parameters
of the norm, independent of any machine or measured family. -/
structure Source (T : JudgmentPresentation) where
  Code : Type
  test : Code → Nat → Nat → Nat
  sentence : Code → T.Formula
  truth : T.Formula → Prop
  meaning : ∀ p, truth (sentence p) ↔ WellFounded (fun x y => test p x y = 1)
  sound : ∀ p, T.derives (T.closed (sentence p)) → truth (sentence p)

variable {T : JudgmentPresentation}

/-- Every program satisfying these laws participates in the norm. -/
structure Certified (D : Source T) where
  code : D.Code
  proof : T.derives (T.closed (D.sentence code))
  binary : ∀ x y, D.test code x y = 0 ∨ D.test code x y = 1
  irrefl : ∀ x, D.test code x x ≠ 1
  trans : ∀ {x y z}, D.test code x y = 1 → D.test code y z = 1 → D.test code x z = 1
  total : ∀ x y, x = y ∨ D.test code x y = 1 ∨ D.test code y x = 1

variable {D : Source T}

def Certified.before (i : Certified D) (x y : Nat) := D.test i.code x y = 1

theorem Certified.wf (i : Certified D) : WellFounded i.before :=
  (D.meaning i.code).mp (D.sound i.code i.proof)

variable {A : Type u} {le lt : A → A → Prop}

/-- For this promotion, ranks are in a well-order. The atomic
SupremumCalibration alone allows a preorder. -/
structure Scale (lt le : A → A → Prop) : Prop where
  wf : WellFounded lt
  trans : ∀ {a b c}, lt a b → lt b c → lt a c
  total : ∀ a b, lt a b ∨ a = b ∨ lt b a
  compare : ∀ a b, le a b ↔ lt a b ∨ a = b

/-- The entire predecessor order of a, including coverage at limit
positions. This rules out using a convenient upper bound as an order type. -/
def HasType (lt : A → A → Prop) (i : Certified D) (a : A) : Prop :=
  ∃ e : StrictEmbedding i.before lt, ∀ b, lt b a ↔ ∃ n, e.embed n = b

/-- A universal property involving no analysis family. All certified
comparisons must have their order types in the chosen scale. -/
structure IsNorm (D : Source T) (lt le : A → A → Prop) (ceiling : A) : Prop where
  scale : Scale lt le
  represented : ∀ i : Certified D, ∃ a, HasType lt i a
  exact : ∀ b, le ceiling b ↔ ∀ i : Certified D, ∀ a, HasType lt i a → le a b

theorem IsNorm.upper {a c : A} {i : Certified D}
    (h : IsNorm D lt le c) (p : HasType lt i a) : le a c :=
  (h.exact c).mp ((h.scale.compare c c).mpr (.inr rfl)) i a p

theorem IsNorm.unique {a b : A} (p : IsNorm D lt le a) (q : IsNorm D lt le b) : a = b := by
  have h := (p.exact b).mpr fun _ _ e => q.upper e
  have g := (q.exact a).mpr fun _ _ e => p.upper e
  rcases (p.scale.compare a b).mp h with ab|eq
  · rcases (p.scale.compare b a).mp g with ba|eq
    · have irr : ∀ x, ¬ lt x x := fun x =>
        p.scale.wf.induction (C := fun z => ¬ lt z z) x (fun y ih hy => ih y hy hy)
      exact False.elim (irr a (p.scale.trans ab ba))
    · exact eq.symm
  · exact eq

/-- A theory-level calibration at a fixed host profile requires the
theory judgment relation, the admitted index type, both families
inhabited and both independent supremum laws. This proves equality of
suprema only. A singleton assigned the correct norm also passes.
Use SourceSpectrum to identify the individual order types. A numerical
compiler or object-base proof needs its own additional contract. -/
structure Calibration (D : Source T) (lt : A → A → Prop)
    {P : Type v} {I : Type w} (s : Scope P (Type w) (Measurement I A)) : Prop where
  theory : s.subject = .theory T
  family : s.admitted = I
  sourceInhabited : Nonempty (Certified D)
  familyInhabited : Nonempty I
  host : s.realization = .host
  external : s.base = none
  measured : Supremum s
  identified : IsNorm D lt s.measurement.le s.measurement.ceiling

variable {P : Type v} {I : Type w} {s : Scope P (Type w) (Measurement I A)}

/-- Full coverage of the source comparison programs under an independently
fixed map from the admitted domain. Two different derivations of one
program may give the same certificate. Every measured rank must be the
order type of its own comparison. A machine family with the same supremum
need not satisfy either requirement. -/
structure SourceSpectrum (D : Source T) (lt : A → A → Prop)
    {I : Type w} (certificate : I → Certified D)
    {P : Type v} (s : Scope P (Type w) (Measurement I A)) : Prop
    extends Calibration D lt s where
  coverage : ∀ i : Certified D, ∃ j, certificate j = i
  exactType : ∀ j a, HasType lt (certificate j) a ↔ s.measurement.rank j = a

variable {certificate : I → Certified D}

/-- Both directions for individual values, even when different
comparison programs have isomorphic orders. -/
theorem SourceSpectrum.range (h : SourceSpectrum D lt certificate s) (a : A) :
    (∃ j, s.measurement.rank j = a) ↔ ∃ i : Certified D, HasType lt i a := by
  constructor
  · rintro ⟨j,e⟩
    exact ⟨certificate j,(h.exactType j a).mpr e⟩
  · rintro ⟨i,t⟩
    obtain ⟨j,rfl⟩ := h.coverage i
    exact ⟨j,(h.exactType j a).mp t⟩

/-- Nonattainment transfers only where it holds on the source side.
The bundle also applies when the theory's norm is attained. -/
theorem SourceSpectrum.omits (h : SourceSpectrum D lt certificate s) {a : A}
    (miss : ∀ i : Certified D, ¬ HasType lt i a) (j : I) :
    s.measurement.rank j ≠ a :=
  fun e => miss (certificate j) ((h.exactType j a).mpr e)

/-- Every upper bound for the measured family is a bound for all
provably well-ordered comparisons, and conversely. -/
theorem Calibration.bounds (h : Calibration D lt s) (b : A) :
    (∀ j, s.measurement.le (s.measurement.rank j) b) ↔
      ∀ i : Certified D, ∀ a, HasType lt i a → s.measurement.le a b :=
  (h.measured.exact b).symm.trans (h.identified.exact b)

/-- A genuine norm at another ceiling prevents promotion, even with
a complete atomic calibration and an otherwise identical profile. -/
theorem wrongBenchmark {c : A} (h : IsNorm D lt s.measurement.le c)
    (ne : s.measurement.ceiling ≠ c) : ¬ Calibration D lt s :=
  fun p => ne (p.identified.unique h)

theorem noTheory (D : Source T) (lt : A → A → Prop) (h : s.subject = .benchmark) :
    ¬ Calibration D lt s := by
  intro p
  cases h.symm.trans p.theory

end OrdinalAnalysis.TheoryNorm

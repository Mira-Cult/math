import OrdinalAnalysis.Adapters

/-!
# Selecting an atomic witness at a fixed mathematical scope

Search terms · typed scope | admitted family | presentation benchmark |
supremum calibration | Provides | rank measurement | explicit realization

An AdapterKey helps a reader find a profile. The profile target below
also fixes its mathematical parameters. A client asks for a dictionary
at the selected target, including the actual object judgment relation,
if one is involved. The independently specified contract is still
responsible for the exact claim to be checked.
-/
set_option autoImplicit false
namespace OrdinalAnalysis.Scoped
open Adapters

universe u v w x y

/-- A notation without a chosen object calculus is a benchmark. In the
component case a result belongs to an analysis of the specified theory
but measures a particular family. Only `theory` selects the actual
calculus for a theory comparison. It still needs a norm theorem. -/
inductive Subject where
  | benchmark
  | component (P : JudgmentPresentation)
  | theory (P : JudgmentPresentation)

/-- Host mathematics makes no numerical realization claim. In the
numerical and machine cases the interpreter itself is part of the scope. -/
inductive Realization where
  | host
  | numeric (N : NumericABI)
  | machine (C : ComputationPresentation)

/-- No ordinal is attached to an operation such as parsing. -/
inductive Unmeasured where
  | unmeasured

/-- The index type ranges over the selected family, for example legal
names or valid launches. The rank order need only be a preorder for
supremum comparisons. -/
structure Measurement (I : Type u) (A : Type v) where
  le : A → A → Prop
  rank : I → A
  ceiling : A

/-- The three types can express application-specific data, including
dependent pairs of a source and its accepted domain. Use Unmeasured
where a rank does not apply. The object base of a certificate is a
separate parameter from the realization of its producer. -/
structure Scope (Presentation : Type u) (Family : Type v) (Measure : Type w) where
  subject : Subject
  presentation : Presentation
  admitted : Family
  measurement : Measure
  realization : Realization
  base : Option NamedBase

variable {P : Type u} {F : Type v} {M : Type w}

def Scope.profile (s : Scope P F M) (key : AdapterKey) : Profile key (Scope P F M) :=
  ⟨s⟩

abbrev At (s : Scope P F M) (key : AdapterKey) (C : Scope P F M → Sort x) :=
  Provides (s.profile key) C

@[instance_reducible] def provide (s : Scope P F M) (key : AdapterKey)
    (C : Scope P F M → Sort x) (h : C s) : At s key C :=
  Adapters.provide (s.profile key) C h

def evidence (s : Scope P F M) (key : AdapterKey)
    (C : Scope P F M → Sort x) [D : At s key C] : C s :=
  D.witness

/-- In a registry, publish the expected scope and contract before any
entry is submitted. Even if the atomic contract uses only some fields
of the scope, the expected and offered profiles must agree in full. -/
structure Fixed (expected : Scope P F M) (C : Scope P F M → Sort x)
    (offered : Scope P F M) where
  matchesScope : expected = offered
  value : C expected

@[instance_reducible] def install (s : Scope P F M) (key : AdapterKey)
    (C : Scope P F M → Sort x) (h : C s) : At s key (Fixed s C) :=
  provide s key (Fixed s C) ⟨rfl, h⟩

def read (s : Scope P F M) (key : AdapterKey)
    (C : Scope P F M → Sort x) [D : At s key (Fixed s C)] : C s :=
  D.witness.value

theorem no_relabel {s t : Scope P F M} (h : s ≠ t) (key : AdapterKey)
    (C : Scope P F M → Sort x) : ¬ Nonempty (At t key (Fixed s C)) :=
  fun ⟨D⟩ => h D.witness.matchesScope

variable {I : Type x} {A : Type y}

/-- Atomic calibration at the stipulated rank, family and ceiling.
This has no consequence for the theory norm without another theorem. -/
abbrev Supremum (s : Scope P F (Measurement I A)) :=
  Capability.Calibration.SupremumCalibration
    s.measurement.le s.measurement.rank s.measurement.ceiling

abbrev Upper (s : Scope P F (Measurement I A)) :=
  Capability.Calibration.SupremumUpperBound
    s.measurement.le s.measurement.rank s.measurement.ceiling

abbrev Least (s : Scope P F (Measurement I A)) :=
  Capability.Calibration.SupremumLeast
    s.measurement.le s.measurement.rank s.measurement.ceiling

/-- Both projections retain precisely the chosen scope. Only the upper
bound uses reflexivity, and only at the nominated ceiling. -/
@[instance_reducible] def upper (s : Scope P F (Measurement I A)) (key : AdapterKey)
    [D : At s key (Fixed s Supremum)]
    (refl : s.measurement.le s.measurement.ceiling s.measurement.ceiling) :
    At s key (Fixed s Upper) :=
  install s key Upper (Capability.Calibration.upper_ofSupremumCalibration
    (read s key Supremum) refl)

@[instance_reducible] def least (s : Scope P F (Measurement I A)) (key : AdapterKey)
    [D : At s key (Fixed s Supremum)] : At s key (Fixed s Least) :=
  install s key Least (Capability.Calibration.least_ofSupremumCalibration
    (read s key Supremum))

/-- The domain of the rank itself is the admitted type. Subtypes or
indexed proofs can put the admission test directly in that domain. -/
def Scope.measured (subject : Subject) (presentation : P)
    (m : Measurement I A) (realization : Realization) (base : Option NamedBase) :
    Scope P (Type x) (Measurement I A) :=
  ⟨subject, presentation, I, m, realization, base⟩

/-- A source indexed by an explicit proof checker. Admission in this
construction is the actual acceptance relation on proof/judgment pairs. -/
def Scope.checked (C : Calculus) : Scope Calculus (C.Proof → C.Judgment → Prop) Unmeasured :=
  ⟨.theory (.ofCalculus C), C, C.accepts, .unmeasured, .host, none⟩

/-- The formula must have precisely the grammar of the selected base. -/
structure BaseClaim where
  base : NamedBase
  formula : base.presentation.Formula

/-- The admitted family consists of literal certificates of this formula.
The producer is host data. No numerical program is required here. -/
def Scope.inBase (B : NamedBase) (f : B.presentation.Formula) :
    Scope BaseClaim (B.presentation.Proof → Prop) Unmeasured :=
  ⟨.theory (.ofCalculus (.ofNamedBase B)), ⟨B, f⟩, fun p => B.presentation.checks p f = true,
    .unmeasured, .host, some B⟩

abbrev Literal (s : Scope BaseClaim F Unmeasured) :=
  Capability.Justification.BaseProof s.presentation.base s.presentation.formula

theorem no_base_erasure (B : NamedBase) (f : B.presentation.Formula) (key : AdapterKey) :
    ¬ Nonempty (At { Scope.inBase B f with base := none } key
      (Fixed (Scope.inBase B f) Literal)) := by
  apply no_relabel
  intro e
  have h : some B = none := congrArg Scope.base e
  cases h

/-- Querying one profile cannot identify two different scopes even if
the same discovery key was used. -/
theorem profile_injective (key : AdapterKey) {s t : Scope P F M}
    (h : s.profile key = t.profile key) : s = t :=
  congrArg Profile.target h

/-- Fix the measured ranks before testing a proposed replacement ceiling.
A purported higher bound also has to satisfy the leastness direction. -/
theorem ceiling_unique (s : Scope P F (Measurement I A))
    (refl : ∀ a, s.measurement.le a a)
    (antisymm : ∀ a b, s.measurement.le a b → s.measurement.le b a → a = b)
    (correct : Supremum s) (b : A)
    (other : Capability.Calibration.SupremumCalibration
      s.measurement.le s.measurement.rank b) :
    s.measurement.ceiling = b :=
  antisymm _ _ ((correct.exact _).mpr ((other.exact _).mp (refl _)))
    ((other.exact _).mpr ((correct.exact _).mp (refl _)))

end OrdinalAnalysis.Scoped

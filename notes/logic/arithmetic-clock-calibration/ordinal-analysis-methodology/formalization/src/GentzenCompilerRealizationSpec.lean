import GentzenOrdinalCapabilities
import ApertureRank

/-! Separate optional capabilities for realized operational rank, not the
ordinal assigned by an analyzer.  No instance is asserted by this file.
The transition relation defines the observation granularity and every legal
reply. The tree contains exactly those transitions (finite child sets may
repeat a branch in a total Nat-indexed presentation).
-/
set_option autoImplicit false

namespace Gentzen.AnalysisSpec.Capability
open Aperture

/-- A tree of actual transitions, not an arbitrary over-budgeted tree. -/
inductive ActualRunTree (T : Target) : Nat → Tree Nat → Prop where
  | terminal (s : Nat) (none : ∀ l y, ¬ T.step s l y) :
      ActualRunTree T s .leaf
  | branch {s : Nat} (label : Nat → Label) (child : Nat → Nat)
      (trees : Nat → Tree Nat)
      (edges : ∀ i, T.step s (label i) (child i))
      (covers : ∀ l y, T.step s l y → ∃ i, label i = l ∧ child i = y)
      (subtrees : ∀ i, ActualRunTree T (child i) (trees i)) :
      ActualRunTree T s (.node trees)

def RankStrict (a b : Tree Nat) : Prop :=
  Tree.Below a b ∧ ¬ Tree.Below b a

def RankSame (a b : Tree Nat) : Prop :=
  Tree.Below a b ∧ Tree.Below b a

/-- Sharpness of the *actual compiled program family*. This is independent
of exact calibration of a codomain order. -/
structure CompilerCofinalitySpec (T : Target) (M : Machine)
    (ceiling : Tree Nat) : Prop where
  totalRunTree : ∀ p, T.source p →
    ∃ t, ActualRunTree T (M.view (M.init p)) t
  upper : ∀ p t, T.source p → ActualRunTree T (M.view (M.init p)) t →
    RankStrict t ceiling
  cofinal : ∀ a, RankStrict a ceiling →
    ∃ p t, T.source p ∧ ActualRunTree T (M.view (M.init p)) t ∧ Tree.Below a t

/-- A fixed source-independent legal notation domain. No request to calculate
the exact ordinal rank of arbitrary code or arbitrary tree is implicit. -/
structure RealizationNotation (ceiling : Tree Nat) where
  legal : Nat → Prop
  tree : Nat → Tree Nat
  below : ∀ a, legal a → RankStrict (tree a) ceiling
  covers : ∀ t, RankStrict t ceiling → ∃ a, legal a ∧ RankSame t (tree a)

/-- A verified lower/upper bound may be any legal rank code. It is a
bound on the actual operational tree, not on a quoted budget. -/
structure RealizedLower (T : Target) (M : Machine) {ceiling : Tree Nat}
    (K : RealizationNotation ceiling) (p : Nat) where
  code : Nat
  legal : K.legal code
  sound : ∀ t, ActualRunTree T (M.view (M.init p)) t →
    Tree.Below (K.tree code) t

structure RealizedUpper (T : Target) (M : Machine) {ceiling : Tree Nat}
    (K : RealizationNotation ceiling) (p : Nat) where
  code : Nat
  legal : K.legal code
  sound : ∀ t, ActualRunTree T (M.view (M.init p)) t →
    Tree.Below t (K.tree code)

/-- One interface, independent of whether its implementation uses choice
or executable code. Bounds are optional and belong to this exact source.
An absent bound makes no claim. -/
structure RealizedProgram (T : Target) (M : Machine) {ceiling : Tree Nat}
    (K : RealizationNotation ceiling) where
  program : Nat
  accepted : T.source program
  actual : ∃ t, ActualRunTree T (M.view (M.init program)) t
  lower : Option (RealizedLower T M K program) := none
  upper : Option (RealizedUpper T M K program) := none

namespace RealizedProgram
variable {T : Target} {M : Machine} {ceiling : Tree Nat} {K : RealizationNotation ceiling}

def AtLeast (r : RealizedProgram T M K) (a : Nat) : Prop :=
  ∃ b, r.lower = some b ∧ Tree.Below (K.tree a) (K.tree b.code)

def AtMost (r : RealizedProgram T M K) (a : Nat) : Prop :=
  ∃ b, r.upper = some b ∧ Tree.Below (K.tree b.code) (K.tree a)

def ExactAt (r : RealizedProgram T M K) (a : Nat) : Prop :=
  r.AtLeast a ∧ r.AtMost a

theorem lowerSound (r : RealizedProgram T M K) {a : Nat} (h : r.AtLeast a)
    {t : Tree Nat} (actual : ActualRunTree T (M.view (M.init r.program)) t) :
    Tree.Below (K.tree a) t := by
  obtain ⟨b,_,le⟩ := h
  exact Tree.trans le (b.sound t actual)

theorem upperSound (r : RealizedProgram T M K) {a : Nat} (h : r.AtMost a)
    {t : Tree Nat} (actual : ActualRunTree T (M.view (M.init r.program)) t) :
    Tree.Below t (K.tree a) := by
  obtain ⟨b,_,le⟩ := h
  exact Tree.trans (b.sound t actual) le

theorem exactSound (r : RealizedProgram T M K) {a : Nat} (h : r.ExactAt a)
    {t : Tree Nat} (actual : ActualRunTree T (M.view (M.init r.program)) t) :
    RankSame t (K.tree a) :=
  ⟨r.upperSound h.2 actual,r.lowerSound h.1 actual⟩

/-- Exactness at an ordinal code follows if the separately certified bounds
agree in rank. Their syntax need not be identical. -/
theorem agreeingBounds (r : RealizedProgram T M K)
    {lo : RealizedLower T M K r.program} {hi : RealizedUpper T M K r.program}
    (l : r.lower = some lo) (u : r.upper = some hi)
    (eq : RankSame (K.tree lo.code) (K.tree hi.code)) : r.ExactAt lo.code :=
  ⟨⟨lo,l,Tree.refl _⟩,⟨hi,u,eq.2⟩⟩
end RealizedProgram

/-- The same type admits a noncomputable classical selector or an executable
Lean definition. Computational status is a property of a particular
implementation (not another mathematical rank promise). -/
structure Realizer (T : Target) (M : Machine) {ceiling : Tree Nat}
    (K : RealizationNotation ceiling) where
  generate : (a : Nat) → K.legal a → RealizedProgram T M K

namespace Realizer
variable {T : Target} {M : Machine} {ceiling : Tree Nat} {K : RealizationNotation ceiling}

noncomputable def ofExistence
    (h : ∀ a, K.legal a → Nonempty (RealizedProgram T M K)) :
    Realizer T M K := ⟨fun a legal => Classical.choice (h a legal)⟩

/-- Coverage is a property of the optional lower certificates, not a second
generator type. Exactness is merely the presence of matching certificates. -/
def Cofinal (R : Realizer T M K) : Prop :=
  ∀ a (legal : K.legal a), (R.generate a legal).AtLeast a

def Exact (R : Realizer T M K) : Prop :=
  ∀ a (legal : K.legal a), (R.generate a legal).ExactAt a

theorem exactIsCofinal (R : Realizer T M K) (h : R.Exact) : R.Cofinal :=
  fun a legal => (h a legal).1

theorem realizationCofinal (R : Realizer T M K) (hR : R.Cofinal)
    (a : Tree Nat) (h : RankStrict a ceiling) :
    ∃ p t, T.source p ∧ ActualRunTree T (M.view (M.init p)) t ∧ Tree.Below a t := by
  obtain ⟨code,legal,same⟩ := K.covers a h
  let result := R.generate code legal
  obtain ⟨t,tree⟩ := result.actual
  exact ⟨result.program,t,result.accepted,tree,
    Tree.trans same.1 (result.lowerSound (hR code legal) tree)⟩

/-- Optional stronger implementation guarantee on the generated source code.
A realizer that uses classical choice for its proof fields can still have a
constructive, independently verified program-code projection. -/
structure PrimitiveRecursive (R : Realizer T M K) (N : NumericABI) where
  programCode : Nat
  exactPR : N.prCheck programCode = true ∧
    ∀ a (legal : K.legal a), N.prDenote programCode a = (R.generate a legal).program
end Realizer

#print axioms RealizedProgram.exactSound
#print axioms Realizer.realizationCofinal
end Gentzen.AnalysisSpec.Capability

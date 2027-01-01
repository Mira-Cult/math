import ControlledReflectionCapabilities
import OrdinalAnalysis.ScopedRefutation

/-! The actual arithmetical all-width termination sentence has no proof at
its own Stock ceiling, but does have a proof at the next ceiling. The
negative request uses the very same statement and calculus as the corresponding
positive request, except for the explicitly selected source grade. -/
set_option autoImplicit false
namespace OrdinalAnalysisAdapters.ControlledReflection.Refutations
open OrdinalAnalysis OrdinalAnalysis.Adapters OrdinalAnalysis.Scoped Z3Source

/-- The formula and finite theory are fixed before a witness is sought. -/
structure Claim where
  ceiling : Nat
  formula : Fm

abbrev Site := Scope Claim (Pf → Prop) Unmeasured

def site (k : Nat) (f : Fm) : Site :=
  ⟨.theory (stockPresentation k), ⟨k,f⟩,
    fun p => infer (Ctx.empty k) p = some ⟨[],[f]⟩, .unmeasured, .host, none⟩

abbrev Literal (s : Site) :=
  Capability.Derivation.LiteralObjectDerivation (stockPresentation s.presentation.ceiling)
    ((stockPresentation s.presentation.ceiling).closed s.presentation.formula)

def key : AdapterKey := ⟨"Stock finite order", "literal controlled arithmetic clock", none⟩

abbrev same (g : Nat) := site (g+2) (GradedClockReflection.Arithmetic.gradeFormula g)
abbrev next (g : Nat) := site (g+3) (GradedClockReflection.Arithmetic.gradeFormula g)
abbrev cut (g d : Nat) := site (g+2) (GradedClockReflection.Arithmetic.widthFormula g d)

/-- Not merely failure to find the proof: the exact same-sort object
judgment has been proved underivable. -/
scoped instance sameSortRefuted (g : Nat) : RefutedAt (same g) key Literal :=
  installRefutation _ _ _ (GradedClockReflection.Arithmetic.absoluteThreshold g).1

scoped instance nextSortProvided (g : Nat) : At (next g) key (Fixed (next g) Literal) :=
  install _ _ _ (Arithmetical.nextSort g)

scoped instance fixedWidthProvided (g d : Nat) : At (cut g d) key (Fixed (cut g d) Literal) :=
  install _ _ _ (Arithmetical.fixedWidth g d)

open scoped OrdinalAnalysisAdapters.ControlledReflection.Refutations in
theorem exactSeparation (g d : Nat) :
    (Literal (same g) → False) ∧ Literal (next g) ∧ Literal (cut g d) :=
  ⟨readRefutation (same g) key Literal, read (next g) key Literal, read (cut g d) key Literal⟩

/-- The recursively axiomatized finite-order union with the actual union
proof predicate, not one of its finite components. -/
def unionPresentation : JudgmentPresentation where
  name := "Stock finite-order union"
  Formula := Fm
  Judgment := Seq
  closed := fun f => ⟨[],[f]⟩
  derives := fun j => ∃ p : Pf, Support.inferOmega p = some j

def unionSite : Scope Fm (Pf → Prop) Unmeasured :=
  ⟨.theory unionPresentation, GradedClockReflection.Arithmetic.unionFormula,
    fun p => Support.inferOmega p = some ⟨[],[GradedClockReflection.Arithmetic.unionFormula]⟩,
    .unmeasured, .host, none⟩

abbrev UnionLiteral (s : Scope Fm (Pf → Prop) Unmeasured) :=
  Capability.Derivation.LiteralObjectDerivation unionPresentation
    (unionPresentation.closed s.presentation)

def unionKey : AdapterKey := ⟨"Stock finite-order union", "literal controlled arithmetic clock", none⟩

scoped instance unionRefuted : RefutedAt unionSite unionKey UnionLiteral :=
  installRefutation _ _ _ GradedClockReflection.Arithmetic.absoluteNoUnion

open scoped OrdinalAnalysisAdapters.ControlledReflection.Refutations in
theorem noUnionProof : UnionLiteral unionSite → False :=
  readRefutation unionSite unionKey UnionLiteral

#print axioms exactSeparation
#print axioms sameSortRefuted
#print axioms unionRefuted
#print axioms noUnionProof
end OrdinalAnalysisAdapters.ControlledReflection.Refutations

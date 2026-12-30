import Lean

/-! The no-gap and closed-boundary theorem for an actual least-closure
collapse, independently of any arithmetic or finite trace syntax.
The ambient existence argument at Ω=ω₁ is mathematical; all order logic
of the boundary calculation is checked here. -/
namespace CollapseBoundary
universe u v

structure Collapse (Arg : Type u) (Ord : Type v) where
  ltA : Arg → Arg → Prop
  ltO : Ord → Ord → Prop
  wfA : WellFounded ltA
  wfO : WellFounded ltO
  transA : ∀ a b c, ltA a b → ltA b c → ltA a c
  transO : ∀ a b c, ltO a b → ltO b c → ltO a c
  asymmO : ∀ a b, ltO a b → ¬ ltO b a
  support : Arg → List Ord
  psi : Arg → Ord
  supportBelow : ∀ a x, x ∈ support a → ltO x (psi a)
  collapseBelow : ∀ a b, ltA a b → (∀ x ∈ support a, ltO x (psi b)) → ltO (psi a) (psi b)
  least : ∀ a β, (∀ x ∈ support a, ltO x β) →
    (∀ b, ltA b a → (∀ x ∈ support b, ltO x β) → ltO (psi b) β) →
    ltO (psi a) β ∨ psi a = β

namespace Collapse
variable {Arg : Type u} {Ord : Type v} (C : Collapse Arg Ord)

inductive Generated (top : Arg) : Ord → Prop where
  | intro (a : Arg) (ha : C.ltA a top) (hs : ∀ x ∈ C.support a, Generated top x) : Generated top (C.psi a)

theorem generatedBelow (top : Arg) {x : Ord} (h : C.Generated top x) : C.ltO x (C.psi top) := by
  induction h with
  | intro a ha hs ih => exact C.collapseBelow a top ha ih

/-- A first missing ordinal is closed under all earlier argument labels.
This is well-founded induction on arguments, not an assumption that
syntactically generated values already form an initial segment. -/
theorem gapClosed (top : Arg) (δ : Ord) (gap : ¬ C.Generated top δ)
    (lower : ∀ x, C.ltO x δ → C.Generated top x) :
    ∀ a, C.ltA a top → (∀ x ∈ C.support a, C.ltO x δ) → C.ltO (C.psi a) δ := by
  intro a
  induction a using C.wfA.induction with
  | h a ih =>
    intro aTop supports
    have hh : ∀ b, C.ltA b a → (∀ x ∈ C.support b, C.ltO x δ) → C.ltO (C.psi b) δ := by
      intro b ba bs
      exact ih b ba (C.transA b a top ba aTop) bs
    rcases C.least a δ supports hh with hlt | he
    · exact hlt
    · exfalso
      apply gap
      rw [← he]
      exact .intro a aTop (fun x hx => lower x (supports x hx))

/-- A terminal empty-support argument denotes exactly the generated
ordinal interval. Every smaller value has a finite generating term.
This theorem does not presume the interval property. -/
theorem belowGenerated (top : Arg) (empty : C.support top = []) (δ : Ord)
    (h : C.ltO δ (C.psi top)) : C.Generated top δ := by
  induction δ using C.wfO.induction with
  | h δ ih =>
    by_cases he : C.Generated top δ
    · exact he
    have lower : ∀ x, C.ltO x δ → C.Generated top x := by
      intro x hx
      exact ih x hx (C.transO x δ (C.psi top) hx h)
    have closed := C.gapClosed top δ he lower
    rcases C.least top δ (by simp [empty]) closed with hl | heq
    · exact False.elim (C.asymmO δ (C.psi top) h hl)
    · rw [heq] at h
      exact False.elim (C.asymmO δ δ h h)

/-- The actual terminal value bounds exactly the generated legal terms. -/
theorem generatedIff (top : Arg) (empty : C.support top = []) (x : Ord) :
    C.Generated top x ↔ C.ltO x (C.psi top) :=
  ⟨C.generatedBelow top,C.belowGenerated top empty x⟩

#print axioms generatedBelow
#print axioms gapClosed
#print axioms belowGenerated
#print axioms generatedIff
end Collapse
end CollapseBoundary

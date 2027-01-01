import Mathlib.SetTheory.Ordinal.Veblen

/-! A cofinal family of lower ranks bounded above by its corresponding
upper ranks, all strictly below epsilon-zero. Pure ordinal argument;
the concrete selected Reader interpretation is supplied separately. -/
set_option autoImplicit false
namespace SelectedArithmetic
open Ordinal
open scoped Ordinal
universe u
def rankImage {A:Type u}(f:A→Bool→Ordinal.{0})(admitted:A→Prop)(full:Bool):Set Ordinal.{0}:=
  {a | ∃ x,admitted x ∧ f x full=a}

theorem rankImageLUB {A:Type u}(f:A→Bool→Ordinal.{0})(admitted:A→Prop)(full:Bool)
    (bounds:∀ x,f x false≤f x true ∧ f x true<ε₀)
    (cofinal:∀ a:Ordinal.{0},a<ε₀→∃ x,admitted x ∧ a<f x false):
    IsLUB (rankImage f admitted full) ε₀:=by
  constructor
  · intro a ha
    obtain ⟨x,_,rfl⟩:=ha
    have b:=bounds x
    cases full
    · exact b.1.trans b.2.le
    · exact b.2.le
  · intro a ha
    by_contra h
    have lt:a<ε₀:=lt_of_not_ge h
    obtain ⟨x,hx,hb⟩:=cofinal a lt
    have e:f x full∈rankImage f admitted full:=⟨x,hx,rfl⟩
    have le:=ha e
    cases full
    · exact (not_lt_of_ge le) hb
    · exact (not_lt_of_ge le) (hb.trans_le (bounds x).1)

theorem rankImageSup {A:Type u}(f:A→Bool→Ordinal.{0})(admitted:A→Prop)(full:Bool)
    (bounds:∀ x,f x false≤f x true ∧ f x true<ε₀)
    (cofinal:∀ a:Ordinal.{0},a<ε₀→∃ x,admitted x ∧ a<f x false):
    sSup (rankImage f admitted full)=ε₀:=by
  apply (rankImageLUB f admitted full bounds cofinal).csSup_eq
  have pos: (0:Ordinal.{0})<ε₀:=by simp
  obtain ⟨x,hx,_⟩:=cofinal 0 pos
  exact ⟨_,x,hx,rfl⟩
theorem cofinalOrdinalSetLUB (S:Set Ordinal.{0})
    (upper:∀ a∈S,a<ε₀)
    (lower:∀ a:Ordinal.{0},a<ε₀→∃ b∈S,a<b):IsLUB S ε₀:=by
  constructor
  · intro a ha
    exact (upper a ha).le
  · intro a ha
    by_contra h
    obtain ⟨b,hb,lt⟩:=lower a (lt_of_not_ge h)
    exact (not_lt_of_ge (ha hb)) lt

theorem cofinalOrdinalSetSup (S:Set Ordinal.{0})
    (upper:∀ a∈S,a<ε₀)
    (lower:∀ a:Ordinal.{0},a<ε₀→∃ b∈S,a<b):sSup S=ε₀:=by
  apply (cofinalOrdinalSetLUB S upper lower).csSup_eq
  obtain ⟨b,hb,_⟩:=lower 0 (by simp)
  exact ⟨b,hb⟩

#print axioms cofinalOrdinalSetSup
#print axioms rankImageSup
end SelectedArithmetic

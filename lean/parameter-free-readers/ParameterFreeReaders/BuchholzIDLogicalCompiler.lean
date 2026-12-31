import ParameterFreeReaders.BuchholzIDLogicalInvariant

namespace ParameterFreeReaders.Buchholz.ID
open ParameterFreeReaders.Buchholz

theorem EIterLogical (B : Bank) (truth : Nat → List Nat → Bool) (h : Proof)
    (hv : LogicalValid B truth h) (n : Nat) : LogicalValid B truth (EIter n h) := by
  induction n with
  | zero => exact hv
  | succ n ih => exact ih

theorem EIterClosed (h : Proof) (hc : h.closed) (n : Nat) : (EIter n h).closed := by
  induction n with
  | zero => exact hc
  | succ n ih => exact ih

theorem EIterSequent (B : Bank) (h : Proof) (n : Nat) : (EIter n h).sequent B=h.sequent B := by
  induction n with
  | zero => rfl
  | succ n ih => exact ih

theorem normalizedIndex (B : Bank) (truth : Nat → List Nat → Bool) (h : Proof)
    (hv : LogicalValid B truth h) (hc : h.closed) (hp : (h.sequent B).positive 0) :
    LogicalIndex B truth 0 (.D 0 (EIter h.degree h)) := by
  refine ⟨_,rfl,?_,?_,EIterClosed h hc _,EIterLogical B truth h hv _⟩
  · simp [EIterDegree]
  · simpa [EIterSequent] using hp

theorem ActualChoice.index {B : Bank} {truth : Nat → List Nat → Bool} {h q : Proof} {n : Nat}
    (hB : B.scoped) (hi : LogicalIndex B truth 0 h) (hh : ActualChoice B truth h n q) :
    LogicalIndex B truth 0 q := by
  have hg := (Proof.indexExposed B hB truth hi).2
  unfold ActualChoice Proof.head at hh
  generalize he : h.expose B truth=e at hh hg
  cases e with
  | ax => cases hh
  | rep s =>
    obtain ⟨hn,rfl⟩ := hh
    exact hg
  | ordinary r p => exact hg n q hh
  | high => cases hh

theorem ActualPath.index {B : Bank} {truth : Nat → List Nat → Bool} {h q : Proof} {xs : List Nat}
    (hB : B.scoped) (hi : LogicalIndex B truth 0 h) (hh : ActualPath B truth h xs q) :
    LogicalIndex B truth 0 q := by
  induction hh with
  | same h => exact hi
  | step choice rest ih => exact ih (choice.index hB hi)

/-- The literal conventional label compiler applies to every actual
numerical path of a logically valid finite source with a positive
level-zero conclusion. All path states retain the logical index
invariant, independently of their ordinal witnesses. -/
theorem compileLogicalPath (B : Bank) (hB : B.scoped) (truth : Nat → List Nat → Bool)
    (ν : Nat) (hν : 0<ν) (h : Proof) (hi : h.initial) (hg : h.grade≤ν)
    (hv : LogicalValid B truth h) (hc : h.closed) (hpos : (h.sequent B).positive 0)
    (xs : List Nat) (q : Proof)
    (hp : ActualPath B truth (.D 0 (EIter h.degree h)) xs q) :
    ∃ t,(compileLegal B truth ν hν h hi hg).walk xs=some t ∧ t.raw.proof=q ∧
      LogicalIndex B truth 0 q ∧ Legal t.raw.term ∧ LT t.raw.term (D 1 .zero) ∧
      LT t.raw.term (D 0 (wrapIter ν h.degree (D ν (D ν (D ν .zero))))) := by
  obtain ⟨t,ht,hq,hl,hcount,hbound⟩ := compileLegalPath B truth ν hν h hi hg xs q hp
  exact ⟨t,ht,hq,hp.index hB (normalizedIndex B truth h hv hc hpos),hl,hcount,hbound⟩

#print axioms ActualChoice.index
#print axioms ActualPath.index
#print axioms compileLogicalPath

end ParameterFreeReaders.Buchholz.ID

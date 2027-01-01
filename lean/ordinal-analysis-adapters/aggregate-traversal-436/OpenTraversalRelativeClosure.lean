import OpenTraversalDecoratedVisibility
import NumericBHModelBit
import TraversalPositionStock

/-! Local relative source WOP for unit, binary sum/product, ordinal
indexed sum, and terminal atom. Exponents use the separate word proof. -/
set_option autoImplicit false
set_option maxHeartbeats 500000
set_option linter.unusedSimpArgs false
open scoped Classical
namespace NativeLongAsk.OrderSemantic.OpenAggregate.ModelTraversal
open NativeLongAsk.OrderSemantic.OpenAggregate.ModelBH
open NativeLongAsk.OrderSemantic.TraversalPosition NativeLongAsk.OrderSemantic.TraversalPath NativeLongAsk.OrderSemantic.ModelAddress
open NativeLongAsk.FinitePlan.Numeric NativeQuery.RawSourceOrder
open Aperture.Bridge Aperture.Code Aperture.PRA
open Z3Source Z3Source.Diagram
open Aperture.Formula Aperture.Names Aperture.Names.Mixed Aperture.Names.Mixed.Numerics
open FiniteOrderAnalysis.HenkinDefinableOrders FiniteOrderAnalysis.HenkinNumericRecursion
open FiniteOrderAnalysis.HenkinOrderProduct
noncomputable section
variable {B : Base}
local notation "L" => Aperture.PRA.lit

def RelChildWF (A : Q B→Prop) (q : Q B) : Prop :=
  ∀ arity i p,Child q arity i p→NoBad B (RelFamily A (childTarget q p))

def RelFiber (A : Q B→Prop) (q arity i a b : Q B) : Prop :=
  ∃ p,Child q arity i p∧RelFamily A (childTarget q p) a b

theorem relFiberNoBad {A : Q B→Prop} {q : Q B} (h : RelChildWF A q) (arity i : Q B) :
    NoBad B (RelFiber A q arity i) := by
  by_cases ex : ∃ p,Child q arity i p
  · obtain ⟨p,hp⟩:=ex
    apply NoBad.mono (h _ _ _ hp)
    rintro a b ⟨r,hr,hv⟩
    rw [childUnique hr hp] at hv
    exact hv
  · rintro ⟨C,⟨x,hx⟩,steps⟩
    obtain ⟨_,_,p,hp,_⟩:=steps x hx
    exact ex ⟨p,hp⟩

theorem relFiberFrom {A : Q B→Prop} {q arity i a b : Q B}
    (ha : RelChildAt A q arity i a) (hb : RelChildAt A q arity i b)
    (lt : relativeM bhComparePR a b≠Z) : RelFiber A q arity i a b := by
  obtain ⟨p,hp,va⟩:=ha
  obtain ⟨r,hr,vb⟩:=hb
  rw [childUnique hr hp] at vb
  exact ⟨p,hp,va,vb,lt⟩

theorem relUnitView {A : Q B→Prop} {q a k : Q B} (h : RelView A q a k) (e : k=L 1) :
    a=Z := by cases h <;> simp only [litEq] at e <;> first | assumption | contradiction

theorem relSumView {A : Q B→Prop} {q a k : Q B} (h : RelView A q a k) (e : k=L 2) :
    (∃ u,a=mkAddress Z u∧RelChildAt A q (L 2) Z u)∨
    (∃ u,a=mkAddress O u∧RelChildAt A q (L 2) O u) := by
  cases h <;> try (simp only [litEq] at e;contradiction)
  case sumLeft u he hu=>exact .inl ⟨u,he,hu⟩
  case sumRight u he hu=>exact .inr ⟨u,he,hu⟩

theorem relProductView {A : Q B→Prop} {q a k : Q B} (h : RelView A q a k) (e : k=L 3) :
    ∃ u v,a=mkBinaryAddress (L 2) u v∧RelChildAt A q (L 2) O u∧RelChildAt A q (L 2) Z v := by
  cases h <;> try (simp only [litEq] at e;contradiction)
  case product u v he hu hv=>exact ⟨u,v,he,hu,hv⟩

theorem relIndexedView {A : Q B→Prop} {q a k : Q B} (h : RelView A q a k) (e : k=L 5) :
    ∃ i u,a=mkBinaryAddress (L 5) i u∧parity i=O∧RelChildAt A q (L 2) (half i) u := by
  cases h <;> try (simp only [litEq] at e;contradiction)
  case indexed i u he hp hu=>exact ⟨i,u,he,hp,hu⟩

theorem relAtomView {A : Q B→Prop} {q a k : Q B} (h : RelView A q a k) (e : k=L 6) :
    ∃ x,a=mkBinaryAddress (L 5) (dbl x) Z∧A x := by
  cases h <;> try (simp only [litEq] at e;contradiction)
  case atom x he hx=>exact ⟨x,he,hx⟩

theorem unitRelNoBad {A : Q B→Prop} {q o : Q B} (T : OpenTag q o) (e : F o=L 1) :
    NoBad B (RelFamily A q) := by
  rintro ⟨C,⟨x,hx⟩,steps⟩
  obtain ⟨y,_,h⟩:=steps x hx
  have a:=relUnitView (relPointView h.1 T) e
  have b:=relUnitView (relPointView h.2.1 T) e
  have nz:=h.2.2
  rw [a,b] at nz
  exact nz (relativeUnit bhComparePR Z).1

theorem reverseCross (a b : Q B) : relativeM bhComparePR (mkAddress O a) (mkAddress Z b)=Z := by
  rw [relativeLocal]
  simp [relativeResult,mkAddressNonzero,mkAddressTag,mkAddressPayload,show (O:Q B)=L 1 from rfl,
    show (Z:Q B)=L 0 from rfl,litEq]
  all_goals simp only [show ∀ t a : Q B,mkAddress t a≠L 0 from mkAddressNonzero,ite_false]

theorem sumRelNoBad {A : Q B→Prop} {q o : Q B} (T : OpenTag q o) (e : F o=L 2)
    (h : RelChildWF A q) : NoBad B (RelFamily A q) := by
  apply NoBad.mono (dependentLexMapNoBad (u:=ModelAddress.tag) (v:=payload) tagVisible payloadVisible
    (natNoBad B) (relFiberNoBad h (L 2)))
  intro a b hab
  rcases relSumView (relPointView hab.1 T) e with ⟨u,rfl,hu⟩|⟨u,rfl,hu⟩
  all_goals rcases relSumView (relPointView hab.2.1 T) e with ⟨v,rfl,hv⟩|⟨v,rfl,hv⟩
  · rw [mkAddressTag,mkAddressTag,mkAddressPayload,mkAddressPayload]
    exact .inr ⟨rfl,relFiberFrom hu hv (by simpa only [relativeLeft] using hab.2.2)⟩
  · rw [mkAddressTag,mkAddressTag]
    exact .inl ((praLtBridge _ _).mp (leR _))
  · exact False.elim (hab.2.2 (reverseCross u v))
  · rw [mkAddressTag,mkAddressTag,mkAddressPayload,mkAddressPayload]
    exact .inr ⟨rfl,relFiberFrom hu hv (by simpa only [relativeRight] using hab.2.2)⟩

theorem productRelNoBad {A : Q B→Prop} {q o : Q B} (T : OpenTag q o) (e : F o=L 3)
    (h : RelChildWF A q) : NoBad B (RelFamily A q) := by
  apply NoBad.mono (dependentLexMapNoBad (u:=child0) (v:=child1) child0Visible child1Visible
    (relFiberNoBad h (L 2) O) (fun _=>relFiberNoBad h (L 2) Z))
  intro a b hab
  obtain ⟨u,v,rfl,hu,hv⟩:=relProductView (relPointView hab.1 T) e
  obtain ⟨x,y,rfl,hx,hy⟩:=relProductView (relPointView hab.2.1 T) e
  rw [mkBinaryLeft,mkBinaryLeft,mkBinaryRight,mkBinaryRight]
  have hh := hab.2.2
  rw [relativeBinary _ _ _ _ _ _ (Or.inl rfl)] at hh
  by_cases ex:relativeM bhComparePR u x=Z
  · rw [ite_eq_left ex] at hh
    by_cases eq:u=x
    · rw [ite_eq_left eq] at hh
      exact .inr ⟨eq,relFiberFrom hv hy hh⟩
    · exact False.elim (hh (ite_eq_right eq))
  · exact .inl (relFiberFrom hu hx ex)

theorem indexedRelNoBad {A : Q B→Prop} {q o : Q B} (T : OpenTag q o) (e : F o=L 5)
    (h : RelChildWF A q) : NoBad B (RelFamily A q) := by
  apply NoBad.mono (dependentLexMapNoBad (u:=child0) (v:=child1) child0Visible child1Visible
    (natNoBad B) (fun i=>relFiberNoBad h (L 2) (half i)))
  intro a b hab
  obtain ⟨i,u,rfl,hi,hu⟩:=relIndexedView (relPointView hab.1 T) e
  obtain ⟨j,v,rfl,hj,hv⟩:=relIndexedView (relPointView hab.2.1 T) e
  rw [mkBinaryLeft,mkBinaryLeft,mkBinaryRight,mkBinaryRight]
  have hh:=hab.2.2
  rw [relativeOdd _ _ _ _ _ hi hj] at hh
  by_cases le:j≤ₚ i
  · rw [ite_eq_left le] at hh
    by_cases eq:i=j
    · rw [ite_eq_left eq] at hh
      exact .inr ⟨eq,relFiberFrom (eq ▸ hu) hv hh⟩
    · exact False.elim (hh (ite_eq_right eq))
  · exact .inl (not_le.mp (fun h=>le ((praLeBridge _ _).mpr h)))

theorem halfChildVisible : VisibleMap B (fun a=>half (child0 a)) := by
  intro Y a x h tx
  have t:=child0Visible h tx
  exact termPRA1 halfPR t

theorem atomRelNoBad {A : Q B→Prop} {q o : Q B} (T : OpenTag q o) (e : F o=L 6)
    (h : NoBad B (fun a b=>A a∧A b∧lessM a b=O)) :
    NoBad B (RelFamily A q) := by
  let R (a b : Q B) := A a∧A b∧lessM a b=O
  have empty : ∀ a : Q B,NoBad B (fun _ _=>False) := by
    intro _;rintro ⟨C,⟨x,hx⟩,steps⟩;obtain ⟨_,_,h⟩:=steps x hx;exact h
  apply NoBad.mono (dependentLexMapNoBad (u:=fun a=>half (child0 a)) (v:=id)
    halfChildVisible (fun _ t=>t) h empty)
  intro a b hab
  obtain ⟨x,rfl,hx⟩:=relAtomView (relPointView hab.1 T) e
  obtain ⟨y,rfl,hy⟩:=relAtomView (relPointView hab.2.1 T) e
  rw [mkBinaryLeft,mkBinaryLeft,halfEven,halfEven]
  have hh:=hab.2.2
  rw [relativeAtom] at hh
  exact .inl ⟨hx,hy,(lessNonzeroIff _ _).mp hh⟩

#print axioms sumRelNoBad
#print axioms productRelNoBad
#print axioms indexedRelNoBad
#print axioms atomRelNoBad
end
end NativeLongAsk.OrderSemantic.OpenAggregate.ModelTraversal

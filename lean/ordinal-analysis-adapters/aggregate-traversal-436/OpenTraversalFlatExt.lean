import OpenTraversalFlatPR
import TraversalStageOrderIso
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option linter.unusedSimpArgs false
namespace NativeLongAsk.OrderSemantic.OpenAggregate
open NativeLongAsk OrdinalAnalysis
open TraversalPositionHost TraversalPosition TraversalPathHost TraversalPath
open NativeQuery.RawSourceOrder
open Aperture.Bridge Aperture.Code Aperture.Batch Aperture.KB Aperture.MarkerAddress

def OpenRowBody (k w i q a o i0 p0 i1 p1 : Nat) : Prop :=
  let tag:=(decode o).1
  let c0:=ChildDataH w i q i0 p0
  let c1:=ChildDataH w i q i1 p1
  ((tag=1 ∧ a=0) ∨
     (tag=2 ∧ a≠0 ∧ ((tagH a=0 ∧ c0 2 0 (payloadH a)) ∨ (tagH a=1 ∧ c0 2 1 (payloadH a)))) ∨
     (tag=3 ∧ a≠0 ∧ tagH a=2 ∧ c0 2 1 (headH a) ∧ c1 2 0 (tailH a)) ∨
     (tag=4 ∧ ((a=Address.code .expNil ∧ ChildH q 1 0 p0) ∨
       (a≠Address.code .expNil ∧ a≠0 ∧ tagH a=4 ∧ c0 1 0 (headH a) ∧ TailDataH w i q i1 (tailH a) ∧ ExpTailH a))) ∨
     (tag=5 ∧ a≠0 ∧ tagH a=5 ∧ headH a%2=1 ∧ c0 2 (headH a/2) (tailH a)) ∨
     (tag=6 ∧ a≠0 ∧ tagH a=5 ∧ headH a%2=0 ∧ tailH a=0 ∧ headH a/2<k))

theorem openRowBodyPrefix {k : Nat} {w w' : List Nat} (h : Prefix w w') {i q a o i0 p0 i1 p1 : Nat}
    (hi : i≤w.length) (hr : OpenRowBody k (pack w) i q a o i0 p0 i1 p1) :
    OpenRowBody k (pack w') i q a o i0 p0 i1 p1 := by
  unfold OpenRowBody at *
  dsimp only at *
  rcases hr with ha|ha|ha|ha|ha|ha
  · exact .inl ha
  · refine .inr (.inl ⟨ha.1,ha.2.1,?_⟩)
    rcases ha.2.2 with hc|hc
    · exact .inl ⟨hc.1,childPrefix h hi hc.2⟩
    · exact .inr ⟨hc.1,childPrefix h hi hc.2⟩
  · exact .inr (.inr (.inl ⟨ha.1,ha.2.1,ha.2.2.1,
      childPrefix h hi ha.2.2.2.1,childPrefix h hi ha.2.2.2.2⟩))
  · refine .inr (.inr (.inr (.inl ⟨ha.1,?_⟩)))
    rcases ha.2 with hn|hc
    · exact .inl hn
    · exact .inr ⟨hc.1,hc.2.1,hc.2.2.1,childPrefix h hi hc.2.2.2.1,
        tailPrefix h hi hc.2.2.2.2.1,hc.2.2.2.2.2⟩
  · exact .inr (.inr (.inr (.inr (.inl ⟨ha.1,ha.2.1,ha.2.2.1,ha.2.2.2.1,
      childPrefix h hi ha.2.2.2.2⟩))))
  · exact .inr (.inr (.inr (.inr (.inr ha))))

theorem openRowPrefix {k : Nat} {w w' : List Nat} (h : Prefix w w') {i : Nat} (hi : i<w.length)
    (hr : OpenRowH k (pack w) i) : OpenRowH k (pack w') i := by
  change test openCanonicalTag (oH (rowH i (pack w))) (qH (rowH i (pack w)))=1 ∧ OpenRowBody k (pack w) i (qH (rowH i (pack w))) (aH (rowH i (pack w))) (oH (rowH i (pack w)))
    (i0H (rowH i (pack w))) (p0H (rowH i (pack w))) (i1H (rowH i (pack w))) (p1H (rowH i (pack w))) at hr
  change test openCanonicalTag (oH (rowH i (pack w'))) (qH (rowH i (pack w')))=1 ∧ OpenRowBody k (pack w') i (qH (rowH i (pack w'))) (aH (rowH i (pack w'))) (oH (rowH i (pack w')))
    (i0H (rowH i (pack w'))) (p0H (rowH i (pack w'))) (i1H (rowH i (pack w'))) (p1H (rowH i (pack w')))
  rw [h.get hi]
  exact ⟨hr.1,openRowBodyPrefix h (Nat.le_of_lt hi) hr.2⟩

theorem openGoodAppend {k : Nat} {w : List Nat} {r : Nat} (h : OpenGoodH k (pack w))
    (hr : OpenRowH k (pack (w++[r])) w.length) : OpenGoodH k (pack (w++[r])) := by
  intro i hi
  rw [unpack_pack,List.length_append,List.length_singleton] at hi
  by_cases il:i<w.length
  · exact openRowPrefix ⟨[r],rfl⟩ il (h i (by rwa [unpack_pack]))
  · have e : i=w.length := by omega
    simpa [e] using hr

def OpenExtend (k : Nat) (w : List Nat) (q a : Nat) : Prop :=
  ∃ w',Prefix w w' ∧ OpenGoodH k (pack w') ∧ Nonempty (Entry w' q a)

theorem openExtendRow {k : Nat} {w : List Nat} (q a o i0 p0 i1 p1 : Nat)
    (h : OpenGoodH k (pack w)) (ht : test openCanonicalTag o q=1)
    (hr : OpenRowBody k (pack w) w.length q a o i0 p0 i1 p1) :
    OpenExtend k w q a := by
  let r:=mkRow q a o i0 p0 i1 p1
  have hp : Prefix w (w++[r]) := ⟨_,rfl⟩
  refine ⟨_,hp,openGoodAppend h ?_,⟨lastEntry w q a o i0 p0 i1 p1⟩⟩
  change test openCanonicalTag (oH (rowH w.length (pack (w++[r])))) (qH (rowH w.length (pack (w++[r]))))=1 ∧ OpenRowBody k (pack (w++[r])) w.length (qH (rowH w.length (pack (w++[r]))))
    (aH (rowH w.length (pack (w++[r])))) (oH (rowH w.length (pack (w++[r]))))
    (i0H (rowH w.length (pack (w++[r])))) (p0H (rowH w.length (pack (w++[r]))))
    (i1H (rowH w.length (pack (w++[r])))) (p1H (rowH w.length (pack (w++[r]))))
  rw [rowLast]
  obtain ⟨eq,ea,eo,ei0,ep0,ei1,ep1⟩:=mkRowFields q a o i0 p0 i1 p1
  change test openCanonicalTag (oH (mkRow q a o i0 p0 i1 p1)) (qH (mkRow q a o i0 p0 i1 p1))=1 ∧ OpenRowBody k (pack (w++[r])) w.length (qH (mkRow q a o i0 p0 i1 p1)) _ _ _ _ _ _
  rw [eq,ea,eo,ei0,ep0,ei1,ep1]
  exact ⟨ht,openRowBodyPrefix hp (Nat.le_refl _) hr⟩

theorem coordTotal {v : Value} {s : Shape} (h : ShapeMeaning v s) {k : Nat} {a b : Address}
    (ha : Coord k s a) (hb : Coord k s b) :
    a=b∨Address.before a b=true∨Address.before b a=true := by
  obtain ⟨R,_⟩:=ShapeMeaning.functorRep.{0} h k
  obtain ⟨x,hx⟩:=R.complete a ((ShapeMeaning.coordExact h k a).mp ha)
  obtain ⟨y,hy⟩:=R.complete b ((ShapeMeaning.coordExact h k b).mp hb)
  rcases (s.functor.obj (RelationalOrder.finite k)).total x y with rfl|h|h
  · exact Or.inl (hx.symm.trans hy)
  · exact Or.inr (Or.inl (hx ▸ hy ▸ (R.exact x y).mpr h))
  · exact Or.inr (Or.inr (hx ▸ hy ▸ (R.exact y x).mpr h))

theorem coordTrans {v : Value} {s : Shape} (h : ShapeMeaning v s) {k : Nat} {a b c : Address}
    (ha : Coord k s a) (hb : Coord k s b) (hc : Coord k s c)
    (h₁ : Address.before a b=true) (h₂ : Address.before b c=true) : Address.before a c=true := by
  obtain ⟨R,_⟩:=ShapeMeaning.functorRep.{0} h k
  obtain ⟨x,hx⟩:=R.complete a ((ShapeMeaning.coordExact h k a).mp ha)
  obtain ⟨y,hy⟩:=R.complete b ((ShapeMeaning.coordExact h k b).mp hb)
  obtain ⟨z,hz⟩:=R.complete c ((ShapeMeaning.coordExact h k c).mp hc)
  rw [←hx,←hy] at h₁
  rw [←hy,←hz] at h₂
  rw [←hx,←hz]
  exact (R.exact _ _).mpr ((s.functor.obj (RelationalOrder.finite k)).trans _ _ _ ((R.exact _ _).mp h₁) ((R.exact _ _).mp h₂))

#print axioms openExtendRow
end NativeLongAsk.OrderSemantic.OpenAggregate

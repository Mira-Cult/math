import OpenTraversalRoot
import TraversalObservations
set_option autoImplicit false
namespace NativeLongAsk.OrderSemantic.OpenAggregate
open NativeLongAsk NativeQuery.NativeAnnotationErasure OrderTraversalShape

def Shape.tag : Shape→Nat
  | .zero=>0 | .one=>1 | .atom=>6
  | .add _ _=>2 | .product _ _=>3 | .exp _=>4 | .indexed _=>5

def Shape.tagReplies : Shape→List Nat
  | .zero | .one | .atom=>[]
  | _=>[0]

theorem ShapeTraversal.observe {s : Shape} {v : MarkedValue} (h : ShapeTraversal s v) :
    ReplyRun (.app v.realize (S.num 0)) s.tagReplies (S.num s.tag) := by
  cases h with
  | zero | atom | one=>
    apply ReplyRun.silent
    apply S.Silent.next (.beta (numValue 0))
    exact .refl _
  | add ha hb=>
    rw [MarkedValue.realize,binaryShape _ _ _ (MarkedValue.realizeClosed _) (MarkedValue.realizeClosed _)]
    exact probeTag _ _ (binaryChildClosed _ _ (MarkedValue.realizeClosed _) (MarkedValue.realizeClosed _)) (.lam _)
  | product ha hb=>
    rw [MarkedValue.realize,binaryShape _ _ _ (MarkedValue.realizeClosed _) (MarkedValue.realizeClosed _)]
    exact probeTag _ _ (binaryChildClosed _ _ (MarkedValue.realizeClosed _) (MarkedValue.realizeClosed _)) (.lam _)
  | exp h=>
    rw [MarkedValue.realize,powerShape _ (MarkedValue.realizeClosed _)]
    exact probeTag _ _ (MarkedValue.realizeClosed _) (MarkedValue.realizeValue _)
  | indexed h _=>
    rw [MarkedValue.realize,indexedShape _ (MarkedValue.realizeClosed _)]
    exact probeTag _ _ (indexedChildClosed _ (MarkedValue.realizeClosed _)) (.lam _)

theorem markedBinaryRun (tag n : Nat) (a b : MarkedValue) :
    ReplyRun (.app (applyBeta (applyBeta (shape (OrderTraversal.binary tag)) a.realize) b.realize) (S.num 0))
      [1,n] (.app (if n=0 then a.realize else b.realize) (S.num 0)) := by
  rw [binaryShape tag _ _ a.realizeClosed b.realizeClosed]
  have h:=probeChoice tag (binaryChildS a.realize b.realize)
    (binaryChildClosed _ _ a.realizeClosed b.realizeClosed) (.lam _) 1
  simp at h
  have hc:=binaryChoice _ _ a.realizeClosed b.realizeClosed a.realizeValue b.realizeValue n
  have h' := h.append hc
  by_cases e : n=0 <;> simpa [e] using h'

theorem markedIndexedRun {f v : MarkedValue} (n : Nat) (h : S.Silent (.app f.realize (S.num n)) v.realize) :
    ReplyRun (.app (applyBeta (shape OrderTraversal.indexed) f.realize) (S.num 0))
      [1,n] (.app v.realize (S.num 0)) := by
  rw [indexedShape _ f.realizeClosed]
  have p:=probeChoice 5 (indexedChildS f.realize) (indexedChildClosed _ f.realizeClosed) (.lam _) 1
  simp at p
  have p' := p.append (indexedChoice _ f.realizeClosed n)
  exact p'.append (.silent (h.appL _))

inductive ShapeChild : Shape→Nat→Shape→Prop where
  | addLeft (a b : Shape) : ShapeChild (.add a b) 0 a
  | addRight (a b : Shape) : ShapeChild (.add a b) 1 b
  | productLeft (a b : Shape) : ShapeChild (.product a b) 0 a
  | productRight (a b : Shape) : ShapeChild (.product a b) 1 b
  | exp (a : Shape) : ShapeChild (.exp a) 0 a
  | indexed (f : Nat→Shape) (n : Nat) : ShapeChild (.indexed f) n (f n)

def Shape.childReplies (s : Shape) (n : Nat) : List Nat :=
  match s with | .exp _=>[1] | _=>[1,n]

theorem ShapeTraversal.child {s a : Shape} {v : MarkedValue} {n : Nat}
    (h : ShapeTraversal s v) (hc : ShapeChild s n a) :
    ∃ w,ShapeTraversal a w ∧ ReplyRun (.app v.realize (S.num 0)) (s.childReplies n) (.app w.realize (S.num 0)) := by
  cases hc <;> cases h
  · rename_i x y hx hy
    exact ⟨x,hx,by simpa [MarkedValue.realize,Shape.childReplies] using markedBinaryRun 2 0 x y⟩
  · rename_i x y hx hy
    exact ⟨y,hy,by simpa [MarkedValue.realize,Shape.childReplies] using markedBinaryRun 2 1 x y⟩
  · rename_i x y hx hy
    exact ⟨x,hx,by simpa [MarkedValue.realize,Shape.childReplies] using markedBinaryRun 3 0 x y⟩
  · rename_i x y hx hy
    exact ⟨y,hy,by simpa [MarkedValue.realize,Shape.childReplies] using markedBinaryRun 3 1 x y⟩
  · rename_i x hx
    refine ⟨x,hx,?_⟩
    rw [MarkedValue.realize,powerShape _ x.realizeClosed]
    exact probeChoice 4 _ x.realizeClosed x.realizeValue 1
  · rename_i f p w hr hs
    exact ⟨w n,hs n,markedIndexedRun n (hr n)⟩

#print axioms ShapeTraversal.observe
#print axioms ShapeTraversal.child
end NativeLongAsk.OrderSemantic.OpenAggregate

import OpenTraversalEval

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace NativeLongAsk.OrderSemantic.OpenAggregate
open NativeLongAsk NativeQuery.NativeAnnotationErasure OrderTraversalShape OrdinalAnalysis

mutual
theorem MarkedValue.realizeClosed (v : MarkedValue) : S.ClosedAt 0 v.realize := by
  cases v with
  | closure b e=>
    change S.ClosedAt 1 ((shape b).sub (NativeQuery.NativeAnnotationErasure.Shape.upSub (envAssign (MarkedValue.realizeEnv e))))
    apply S.closedSub
    intro i
    cases i with
    | zero=>exact Nat.zero_lt_one
    | succ i=>exact S.closedRen (envAssignClosed (realizeEnvClosed e) i) (·+1) (fun j hj=>by omega)
  | poly b e=>exact S.closedSub _ _ _ (envAssignClosed (realizeEnvClosed e))
  | zero | atom | one | plus | times | power | sum=>decide
  | plusLeft a=>exact applyBetaClosed (by decide) a.realizeClosed
  | timesLeft a=>exact applyBetaClosed (by decide) a.realizeClosed
  | add a b=>exact applyBetaClosed (applyBetaClosed (by decide) a.realizeClosed) b.realizeClosed
  | product a b=>exact applyBetaClosed (applyBetaClosed (by decide) a.realizeClosed) b.realizeClosed
  | exp a=>exact applyBetaClosed (by decide) a.realizeClosed
  | indexed f=>exact applyBetaClosed (by decide) f.realizeClosed
theorem MarkedValue.realizeEnvClosed (e : List MarkedValue) : ∀ x∈realizeEnv e,S.ClosedAt 0 x := by
  cases e with
  | nil=>simp [realizeEnv]
  | cons a e=>
    intro x h
    rcases List.mem_cons.mp h with rfl|h
    · exact a.realizeClosed
    · exact realizeEnvClosed e x h
end

theorem markedNumeral (n : Nat) : (MarkedValue.ofValue (OrderSemantic.numeral n)).realize=S.num n := by
  rw [MarkedValue.realizeOfValue]
  change NativeQuery.NativeAnnotationErasure.Shape.gen ((NativeQuery.NativeAnnotationErasure.Shape.lam (.lam (shape (iterateBody n)))).sub (envAssign []))=S.num n
  rw [numShape,iterShape]
  simp [NativeQuery.NativeAnnotationErasure.Shape.sub,iterSub,NativeQuery.NativeAnnotationErasure.Shape.upSub,NativeQuery.NativeAnnotationErasure.Shape.ren]

/-- The actual represented all-input shape, together with its exact
traversal realizers for each recursively indexed child. -/
inductive ShapeTraversal : Shape→MarkedValue→Prop where
  | zero : ShapeTraversal .zero .zero
  | atom : ShapeTraversal .atom .atom
  | one : ShapeTraversal .one .one
  | add {A B : Shape} {a b : MarkedValue} : ShapeTraversal A a → ShapeTraversal B b → ShapeTraversal (.add A B) (.add a b)
  | product {A B : Shape} {a b : MarkedValue} : ShapeTraversal A a → ShapeTraversal B b → ShapeTraversal (.product A B) (.product a b)
  | exp {A : Shape} {a : MarkedValue} : ShapeTraversal A a → ShapeTraversal (.exp A) (.exp a)
  | indexed {A : Nat→Shape} {f : MarkedValue} {w : Nat→MarkedValue} :
      (∀ n,S.Silent (.app f.realize (S.num n)) (w n).realize) →
      (∀ n,ShapeTraversal (A n) (w n)) → ShapeTraversal (.indexed A) (.indexed f)

theorem MarkedValue.toShapeTraversal {m : MarkedValue} {v : Value} {A : RelationalOrder.{0}}
    (h : Meaning v A) (he : m.erase .zero=v) :
    ∃ s,ShapeMeaning (m.erase marker) s ∧ ShapeTraversal s m ∧ s.order (RelationalOrder.finite 0)=A := by
  induction h generalizing m with
  | zero=>
    cases m <;> simp [MarkedValue.erase] at he
    · exact ⟨.zero,.zero,.zero,rfl⟩
    · exact ⟨.atom,.atom,.atom,rfl⟩
  | one=>
    cases m <;> simp [MarkedValue.erase] at he
    exact ⟨.one,.one,.one,rfl⟩
  | add ha hb ia ib=>
    cases m <;> simp [MarkedValue.erase] at he
    rename_i a b
    obtain ⟨x,hx,hx',ex⟩:=ia he.1
    obtain ⟨y,hy,hy',ey⟩:=ib he.2
    exact ⟨.add x y,.add hx hy,.add hx' hy',by simp [Shape.order,ex,ey]⟩
  | product ha hb ia ib=>
    cases m <;> simp [MarkedValue.erase] at he
    rename_i a b
    obtain ⟨x,hx,hx',ex⟩:=ia he.1
    obtain ⟨y,hy,hy',ey⟩:=ib he.2
    exact ⟨.product x y,.product hx hy,.product hx' hy',by simp [Shape.order,ex,ey]⟩
  | exp ha ia=>
    cases m <;> simp [MarkedValue.erase] at he
    obtain ⟨x,hx,hx',ex⟩:=ia he
    exact ⟨.exp x,.exp hx,.exp hx',by simp [Shape.order,ex]⟩
  | indexed hr hm ih=>
    cases m <;> simp [MarkedValue.erase] at he
    rename_i f
    have hw (n : Nat) := Run.markedEval (hr n)
      (.app f (MarkedValue.ofValue (OrderSemantic.numeral n)))
      (by simp [MarkedTask.erase,he,MarkedValue.eraseOfValue])
    let w (n : Nat) := Classical.choose (hw n)
    have hs (n : Nat) := ih n (Classical.choose_spec (hw n)).1
    let s (n : Nat) := Classical.choose (hs n)
    have hh (n : Nat) := Classical.choose_spec (hs n)
    refine ⟨.indexed s,.indexed (v:=fun n=>(w n).erase marker) ?_ (fun n=>(hh n).1),
      .indexed (w:=w) ?_ (fun n=>(hh n).2.1),?_⟩
    · intro n
      have e := (Classical.choose_spec (hw n)).2.1
      simpa [w,MarkedTask.erase,MarkedValue.eraseOfValue] using e
    · intro n
      have e := (Classical.choose_spec (hw n)).2.2
      simpa [w,MarkedTask.realize,markedNumeral] using e
    · simp only [Shape.order]
      congr 1
      funext i
      exact (hh i.down).2.2

#print axioms MarkedValue.toShapeTraversal
end NativeLongAsk.OrderSemantic.OpenAggregate

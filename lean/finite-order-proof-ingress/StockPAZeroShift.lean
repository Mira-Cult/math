import StockPAOuterShift

/-! Exact actual symbolic MulZero shape transport. Neither the context
formulas nor a dummy proof seed are substituted by a printing heuristic. -/
namespace StockPAZeroShift
open Z3Source RichGentzen RichGentzen.Signed
open StockScopeFieldShift StockPAOuterShift
open StockPALeavesSymbolicThree
  (numberFromZero numberZero moveClose testBody invMatrix stepBody mulZ impF impT rightF)

theorem invar (n : Nat) (a : E) :
    shift n (.invariant a) = .invariant (shift n a) := by
  simp only [E.invariant,E.iff,E.arr,E.up2,shift,up]

theorem induc (n : Nat) (a : E) :
    shift n (.induct a) = .induct (shift n a) := by
  simp only [E.induct,E.arr,shift,up]

theorem tst (n : Nat) (a : E) : shift n (testBody a) = testBody (shift n a) := by
  simp only [testBody,E.arr,shift,up,invar,induc]

theorem invM (n : Nat) (a : E) : shift n (invMatrix a) = invMatrix (shift n a) := by
  simp only [invMatrix,E.arr,E.iff,shift,E.up2,up]

theorem stepB (n : Nat) (a : E) : shift n (stepBody a) = stepBody (shift n a) := by
  simp only [stepBody,E.arr,shift,up]

theorem eqShift (n : Nat) (a b : E) :
    shift n (E.equality .nat a b) = E.equality .nat (shift n a) (shift n b) := by
  simp only [E.equality,shift,numberShift]

theorem simpleMove (n : Nat) (Q a b : E) (d : Line) :
    tree n (moveClose Q a b d) = moveClose (shift n Q) (shift n a) (shift n b) (line n d) := by
  simp only [moveClose,impT,E.arr,tree,shift,invM,plug]

theorem zeroMoved {n : Nat} {C D : Br} (h : Aligned n C D) (b : E) (d : Line) :
    numberFromZero C (shift n b) (line n d) = tree n (numberFromZero D b d) := by
  have same := freshMatch h 1
  have label : bound C = n+bound D := h
  unfold numberFromZero
  dsimp only
  rw [same,label]
  simp only [impF,tree,shift,tst,invar,induc,stepB,simpleMove]

theorem zeroBase {n : Nat} {C D : Br} (h : Aligned n C D) :
    numberZero C = tree n (numberZero D) := by
  have same := freshMatch h 1
  have label : bound C = n+bound D := h
  unfold numberZero
  dsimp only
  rw [same,label]
  simp only [impF,tree,shift,tst,invar,induc,stepB]

theorem mulZero {n : Nat} {C D : Br} (h : Aligned n C D) (wrong : Bool) :
    mulZ C wrong = tree n (mulZ D wrong) := by
  unfold mulZ
  let raw := E.equality .nat (.mul (.slot 0) .zero) .zero
  refine outerNat h raw ?_
  intro x E' F' h'
  have l := zeroMoved (alignNeg h' (E.number (.mul x .zero)))
    (.mul x .zero) (.sym (.mulZ x))
  have r := zeroBase (alignNeg (alignNeg h' (.conj (.number .zero) (.eq (.mul x .zero) .zero))) (.number .zero))
  simp only [shift,tree,numberShift,line] at l r ⊢
  rw [l,r]
  cases wrong <;> rfl

#print axioms mulZero
end StockPAZeroShift

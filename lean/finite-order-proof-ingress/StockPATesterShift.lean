import StockPAZeroShift

/-! Open continuation naturality of the actual symbolic Number engine.
No occurrence of the ambient dummy seed is transported here. -/
namespace StockPATesterShift
open Z3Source RichGentzen RichGentzen.Signed StockPAOuterShift StockPAZeroShift
open StockScopeFieldShift (Aligned alignPos alignNeg freshMatch)
open StockPALeavesSymbolicThree (impT impF rightF leftT testBody invMatrix stepBody)
open StockPALeavesSymbolicSix
local notation "S" => StockScopeFieldShift.shift
local notation "P" => StockScopeFieldShift.plug
local notation "U" => StockScopeFieldShift.up

def Continuation (n : Nat) (f g : Finish) : Prop :=
  ∀ {C D : Br}, Aligned n C D → f C = tree n (g D)

def Pair (n : Nat) (p q : Tester) : Prop :=
  p.head = S n q.head ∧ p.drawn = q.drawn ∧
  (∀ a, p.arg (S n a) = S n (q.arg a)) ∧
  (∀ f g, Continuation n f g → Continuation n (fun C => p.start C f) (fun D => q.start D g)) ∧
  (∀ a f g, Continuation n f g →
    Continuation n (fun C => p.step (S n a) C f) (fun D => q.step a D g)) ∧
  (∀ a b d f g, Continuation n f g →
    Continuation n (fun C => p.move (S n a) (S n b) (line n d) C f)
      (fun D => q.move a b d D g))

def ProgramPair (n : Nat) (f g : Program) : Prop :=
  ∀ {p q : Tester}, Pair n p q → ∀ {a b}, Continuation n a b →
    Continuation n (fun C => f p C a) (fun D => g q D b)

theorem rightTrue {n : Nat} {C D : Br} (h : Aligned n C D) (a b : E) :
    Aligned n (rightT (S n a) (S n b) C) (rightT a b D) :=
  alignPos (alignNeg (alignNeg h (.conj a (.neg b))) (.neg b)) b

theorem leftTrue {n : Nat} {C D : Br} (h : Aligned n C D) (a b : E) :
    Aligned n (leftT (S n a) (S n b) C) (leftT a b D) :=
  alignNeg (alignNeg h (.conj a (.neg b))) a

theorem stepArg (n : Nat) (a : E) : S n (stepRaw a) = stepRaw (S n a) := by
  simp only [stepRaw,E.arr,StockScopeFieldShift.shift,U]

theorem stepBaseEq {n : Nat} (Q a : E) {f g : Finish} (h : Continuation n f g) :
    Continuation n (fun C => stepBase (S n Q) (S n a) C f) (fun D => stepBase Q a D g) := by
  intro C D scope
  let l := E.ap Q a
  let r := E.ap Q (.succ a)
  have same := h (rightTrue (alignPos scope (.arr l r)) l r)
  simp only [stepBase,tree,impT,E.arr,StockScopeFieldShift.shift,U]
  exact congrArg (fun p => Tree.allT 0 (stepRaw (S n Q)) (S n a)
      (impT (S n l) (S n r) (.clash (S n Q) (S n a)) p)) same

theorem moveBaseEq {n : Nat} (Q a b : E) (d : Line) {f g : Finish}
    (h : Continuation n f g) :
    Continuation n (fun C => moveBase (S n Q) (S n a) (S n b) (line n d) C f)
      (fun D => moveBase Q a b d D g) := by
  intro C D scope
  let l := E.ap Q a
  let r := E.ap Q b
  let x := E.arr l r
  let y := E.arr r l
  let z := E.eq a b
  let I := E.conj x y
  let A := E.plug a 1 (invMatrix Q)
  have sc := alignPos (alignPos scope (.all 0 A)) (.arr z I)
  have hd := rightTrue (alignPos (alignPos (rightTrue sc z I) y) x) l r
  have same := h hd
  unfold moveBase
  simp only [tree,impT,E.arr,StockScopeFieldShift.shift,invM,P]
  rw [← invM n Q,← P n (invMatrix Q) a 1]
  -- The two implication and AllT paths frame exactly the same continuation.
  exact congrArg (fun p =>
      Tree.allT 0 (.all 0 (S n (invMatrix Q))) (S n a)
        (.allT 0 (S n A) (S n b)
          (impT (S n z) (S n I) (.clashE (line n d)) (.andT (S n x) (S n y)
            (impT (S n l) (S n r) (.clash (S n Q) (S n a)) p))))) same

theorem baseEq (n : Nat) (q : E) : Pair n (base (S n q)) (base q) := by
  refine ⟨rfl,rfl,fun _ => rfl,?_,?_,?_⟩
  · intro f g h C D d
    exact h d
  · intro a f g h
    exact stepBaseEq q a h
  · intro a b d f g h
    exact moveBaseEq q a b d h

theorem shiftEq {n : Nat} {p q : Tester} (ok : Pair n p q) (a : E)
    {f g : Br → Finish → Tree}
    (old : ∀ k l, Continuation n k l →
      Continuation n (fun C => f C k) (fun D => g D l)) :
    Pair n (StockPALeavesSymbolicSix.shift p (S n a) f) (StockPALeavesSymbolicSix.shift q a g) := by
  obtain ⟨head,_,arg,start,step,move⟩ := ok
  refine ⟨head,rfl,?_,?_,?_,?_⟩
  · intro v
    exact arg (.add a v)
  · intro u v h
    exact old _ _ (move a (.add a .zero) (.sym (.addZ a)) u v h)
  · intro b u v h
    exact step (.add a b) _ _ (move (.succ (.add a b)) (.add a (.succ b)) (.sym (.addS a b)) u v h)
  · intro a' b d u v h
    exact move (.add a a') (.add a b) (.add (.refl a) d) u v h

theorem scaleEq {n : Nat} {p q : Tester} (ok : Pair n p q) (a : E)
    {f g : Program} (program : ProgramPair n f g) :
    Pair n (scale p (S n a) f) (scale q a g) := by
  obtain ⟨head,drawn,arg,start,step,move⟩ := ok
  refine ⟨head,rfl,?_,?_,?_,?_⟩
  · intro v
    exact arg (.mul a v)
  · intro u v h
    exact start _ _ (move .zero (.mul a .zero) (.sym (.mulZ a)) u v h)
  · intro b u v h
    have linked := shiftEq (p := p) (q := q) ⟨head,drawn,arg,start,step,move⟩ (.mul a b)
      (f := fun C k => k C) (g := fun D k => k D) (fun _ _ c => c)
    intro C D sc
    exact program linked (move (.add (.mul a b) a) (.mul a (.succ b)) (.sym (.mulS a b)) u v h) sc
  · intro a' b d u v h
    exact move (.mul a a') (.mul a b) (.mul (.refl a) d) u v h

#print axioms baseEq
#print axioms shiftEq
#print axioms scaleEq
end StockPATesterShift

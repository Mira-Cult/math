import StockPATesterShift

/-! The actual author's Number recursion has three active syntax
combinators; all other cases go through one explicit legacy Number
guard program. The latter is not assumed to be syntactically ground. -/
namespace StockPANumberProgramShift
open Z3Source RichGentzen RichGentzen.Signed StockPAOuterShift StockPAZeroShift
open StockPATesterShift
open StockScopeFieldShift (Aligned alignPos alignNeg freshMatch)
open StockPALeavesSymbolicThree (impF impT rightF leftT testBody invMatrix stepBody)
open StockPALeavesSymbolicSix
local notation "S" => StockScopeFieldShift.shift

theorem viewEq {n : Nat} {p q : Tester} (h : Pair n p q) (a : E) :
    p.view (S n a) = S n (q.view a) := by
  change p.head.ap (p.arg (S n a)) = _
  rw [h.1,h.2.2.1]
  rfl

theorem witnessEq {n : Nat} {p q : Tester} (h : Pair n p q) :
    p.witness = S n q.witness := by
  unfold Tester.witness
  rw [h.2.1]
  cases q.drawn
  · exact h.1
  · exact congrArg (E.abs 0) (viewEq h (.slot 0))

theorem closeEq {n : Nat} {p q : Tester} (h : Pair n p q) (a : E) :
    StockPALeavesSymbolicSix.close p (S n a) = tree n (StockPALeavesSymbolicSix.close q a) := by
  unfold StockPALeavesSymbolicSix.close
  rw [h.1,h.2.2.1]
  rfl

theorem enterPos {n : Nat} {p q : Tester} (h : Pair n p q) (a : E) {f g : Finish}
    (done : Continuation n f g) :
    Continuation n (fun C => enterT p (S n a) C f) (fun D => enterT q a D g) := by
  intro C D roof
  unfold enterT
  rw [h.2.1]
  cases b : q.drawn
  · exact done roof
  · have V₀ := viewEq h (.slot 0)
    have V := viewEq h a
    change Tree.betaT 0 (p.view (.slot 0)) (S n a) (f (pos (p.view (S n a))::C)) =
      Tree.betaT 0 (S n (q.view (.slot 0))) (S n a) (tree n (g (pos (q.view a)::D)))
    change p.view (.slot 0) = S n (q.view (.slot 0)) at V₀
    rw [V₀,V]
    exact congrArg (Tree.betaT 0 (S n (q.view (.slot 0))) (S n a)) (done (alignPos roof _))

theorem enterNeg {n : Nat} {p q : Tester} (h : Pair n p q) (a : E) {f g : Finish}
    (done : Continuation n f g) :
    Continuation n (fun C => enterF p (S n a) C f) (fun D => enterF q a D g) := by
  intro C D roof
  unfold enterF
  rw [h.2.1]
  cases b : q.drawn
  · exact done roof
  · have V₀ := viewEq h (.slot 0)
    have V := viewEq h a
    change Tree.betaF 0 (p.view (.slot 0)) (S n a) (f (neg (p.view (S n a))::C)) =
      Tree.betaF 0 (S n (q.view (.slot 0))) (S n a) (tree n (g (neg (q.view a)::D)))
    change p.view (.slot 0) = S n (q.view (.slot 0)) at V₀
    rw [V₀,V]
    exact congrArg (Tree.betaF 0 (S n (q.view (.slot 0))) (S n a)) (done (alignNeg roof _))

def Legacy (n : Nat) : Prop := ∀ a, ProgramPair n (fromOldNumber (S n a)) (fromOldNumber a)

theorem numberProgram (n : Nat) (legacy : Legacy n) (a : E) :
    ProgramPair n (numProgram (S n a)) (numProgram a) := by
  induction a with
  | zero =>
    intro p q ok f g done
    exact ok.2.2.2.1 f g done
  | succ a ih =>
    intro p q ok f g done
    intro C D h
    exact ih ok (ok.2.2.2.2.1 a f g done) h
  | add a b il ir =>
    intro p q ok f g done
    intro C D h
    exact ir (shiftEq ok a (fun _ _ tails => il ok tails)) done h
  | mul a b il ir =>
    intro p q ok f g done
    intro C D h
    exact ir (scaleEq ok a il) done h
  | slot | p | bot | eq | ap | abs | neg | conj | all =>
    exact legacy _

#print axioms witnessEq
#print axioms enterPos
#print axioms enterNeg
#print axioms numberProgram
end StockPANumberProgramShift

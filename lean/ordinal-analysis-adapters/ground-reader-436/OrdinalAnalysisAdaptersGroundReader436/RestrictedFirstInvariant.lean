import OrdinalAnalysisAdaptersGroundReader436.RestrictedSecondInvariant
import OrdinalAnalysisAdaptersGroundReader436.RestrictedFirstStepRead
/-! Exact finite arithmetic of the first-coordinate decoder. The
bounded invariant tracks both coordinates of the original code. -/
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 6000
namespace Ground.Tuple.Edge.FirstInvariant
open L2Logic.L2 L2Logic.RCA0 L2Logic.RCA0.Context LogicCommon.Hilbert
open L2Logic.CodedOmega (pairFormula)
open PALogic.Spec.PA (Term)
open PALogic.PAControls (term_subst_of_not_mem)
open L2Logic.ACA0.Context (safeNumZero)
open TraceArithmetic (assumeF obtainEx safe)
open SecondInvariant (bound growLt growSucc zeroBound)
variable {Γ : List Form}

def witness (i u : Term) := Form.ex0 8
  (.and (.lt (v 8) (bound i)) (pairFormula u (v 8) i))
def boundedEx (i u : Term) := Form.neg (.all0 8
  (.imp (.lt (v 8) (bound i)) (.neg (pairFormula u (v 8) i))))
def Has (i u : Term) := Form.and (.lt u (bound i)) (boundedEx i u)

private theorem allMap {p q : Form} (x : Nat) (d : D [] (.imp p q)) :
    D [] (.imp (.all0 x p) (.all0 x q)) :=
  Derives.mp (.ax (.all0Dist x p q) trivial trivial) (.gen0 x d)
private theorem shift (x : Nat) (a b : Form) :
    D [] (.iff (.ex0 x (.and a b)) (.neg (.all0 x (.imp a (.neg b))))) :=
  iffIntro ((under []).contrapos (allMap x (hilbert.dni (.imp a (.neg b)))))
    ((under []).contrapos (allMap x (hilbert.dne (.imp a (.neg b)))))
theorem unpack {i u : Term} (h : D Γ (Has i u)) : D Γ (witness i u) :=
  mp ((under Γ).iff_mpr (lift (shift 8 (.lt (v 8) (bound i)) (pairFormula u (v 8) i)))) (right h)

theorem pack {i u : Term} (h : D Γ (.lt u (bound i))) (e : D Γ (witness i u)) :
    D Γ (Has i u) :=
  pair h (mp ((under Γ).iff_mp (lift (shift 8 (.lt (v 8) (bound i)) (pairFormula u (v 8) i)))) e)

private theorem moveX {a y w z : Term} (p : D Γ (pairFormula a y z))
    (e : D Γ (.eq a w)) : D Γ (pairFormula w y z) := by
  have s := congrAddLeft y e
  exact eqTrans p (congrAddLeft (.add y y) (congrMul s (congrSucc s)))

private theorem basePair : D Γ (pairFormula .zero .zero .zero) := by
  have z : D Γ (.eq (.add .zero .zero) .zero) := lift (zero_add .zero)
  have m : D Γ (.eq (.mul (.add .zero .zero) (.succ (.add .zero .zero))) .zero) :=
    eqTrans (congrMul z (congrSucc z)) (lift (zero_mul (.succ .zero)))
  exact eqTrans z (eqSymm (eqTrans (congrAdd m z) z))

theorem base {u : Term} (e : D Γ (.eq .zero u))
    (hi : 8∉u.vars) : D Γ (Has .zero u) := by
  apply pack (mp (ltRwLeft _ e) (zeroBound .zero))
  have p := moveX basePair e
  apply ex0Intro (s:=.zero) (safeNumZero _ _)
  simpa [Form.and,Form.subst0,Term.subst,pairFormula,bound,term_subst_of_not_mem _ _ _ hi]
    using (pair (zeroBound .zero) p)

def sel := Form.or (.and (.eq (v 20) .zero) (.eq (v 19) (v 21)))
  (.and (.neg (.eq (v 20) .zero)) (.eq (v 19) (v 22)))

/-- Both exact arithmetic branches of the actual first-coordinate
recurrence, with the second decoder's checked witness at the next index.
The selector's tested value and both computation results are explicit. -/
theorem stepArithmetic
    (ha : D Γ (.lt (v 2) (bound (v 1))))
    (hb : D Γ (.lt (v 8) (bound (v 1))))
    (old : D Γ (pairFormula (v 2) (v 8) (v 1)))
    (new : D Γ (pairFormula (v 10) (v 20) (.succ (v 1))))
    (yes : D Γ (.eq (v 21) (.succ (v 8))))
    (pred : D Γ FirstStepRead.predResult) (s : D Γ sel) :
    D Γ (Has (.succ (v 1)) (v 19)) := by
  apply byOr pred
  · let A := Form.and (.eq (v 2) .zero) (.eq (v 22) .zero)
    have p : D (Γ++[A]) A := hyp (by simp)
    have reset := PairStep.reset (more A old) (left p)
    have secondZero := right (pairUnique (more A new) reset)
    apply byOr (more A s)
    · let B := Form.and (.eq (v 20) .zero) (.eq (v 19) (v 21))
      have r : D (Γ++[A]++[B]) B := hyp (by simp)
      have eq := eqTrans (right r) (more B (more A yes))
      apply pack (mp (ltRwLeft _ (eqSymm eq)) (growSucc (more B (more A hb))))
      apply ex0Intro (s:=.zero) (safe rfl)
      exact pair (zeroBound (.succ (v 1))) (moveX (more B reset) (eqSymm eq))
    · let B := Form.and (.neg (.eq (v 20) .zero)) (.eq (v 19) (v 22))
      have r : D (Γ++[A]++[B]) B := hyp (by simp)
      exact absurdTo (left r) (more B secondZero)
  · let A := Form.eq (v 2) (.succ (v 22))
    have p : D (Γ++[A]) A := hyp (by simp)
    have next := PairStep.advance (more A old) p
    have secondSucc := right (pairUnique (more A new) next)
    apply byOr (more A s)
    · let B := Form.and (.eq (v 20) .zero) (.eq (v 19) (v 21))
      have r : D (Γ++[A]++[B]) B := hyp (by simp)
      exact absurdTo (lift (.ax (.pa1 (v 8)) trivial trivial))
        (eqTrans (eqSymm (more B secondSucc)) (left r))
    · let B := Form.and (.neg (.eq (v 20) .zero)) (.eq (v 19) (v 22))
      have r : D (Γ++[A]++[B]) B := hyp (by simp)
      have smaller : D (Γ++[A]++[B]) (.lt (v 22) (v 2)) :=
        mp (ltRwRight _ (eqSymm (more B p))) (ltSuccFromEq (eqRefl _))
      have bound22 := growLt (ltTrans smaller (more B (more A ha)))
      apply pack (mp (ltRwLeft _ (eqSymm (right r))) bound22)
      apply ex0Intro (s:=.succ (v 8)) (safe rfl)
      exact pair (growSucc (more B (more A hb))) (moveX (more B next) (eqSymm (right r)))

#print axioms base
#print axioms stepArithmetic
end Ground.Tuple.Edge.FirstInvariant

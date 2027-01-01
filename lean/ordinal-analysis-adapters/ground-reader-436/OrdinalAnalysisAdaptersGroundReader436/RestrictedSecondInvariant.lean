import OrdinalAnalysisAdaptersGroundReader436.RestrictedPairStep
import OrdinalAnalysisAdaptersGroundReader436.RestrictedSecondStep
/-! Arithmetic portion of the bounded invariant for the real second
projection. The bound is on both decoded coordinates; the existential
is represented as a negated guarded universal. -/
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 6000
namespace Ground.Tuple.Edge.SecondInvariant
open L2Logic.L2 L2Logic.RCA0 L2Logic.RCA0.Context LogicCommon.Hilbert
open L2Logic.CodedOmega (pairFormula)
open PALogic.Spec.PA (Term)
open PALogic.PAControls (term_subst_of_not_mem)
open L2Logic.ACA0.Context (safeNumZero)
open TraceArithmetic (assumeF obtainEx safe)
open PairStep
variable {Γ : List Form}
def bound (i : Term) := Term.succ (.add i i)
def witness (i u : Term) := Form.ex0 8
  (.and (.lt (v 8) (bound i)) (pairFormula (v 8) u i))
def boundedEx (i u : Term) := Form.neg (.all0 8
  (.imp (.lt (v 8) (bound i)) (.neg (pairFormula (v 8) u i))))
def Has (i u : Term) := Form.and (.lt u (bound i)) (boundedEx i u)

private theorem allMap {p q : Form} (x : Nat) (d : D [] (.imp p q)) :
    D [] (.imp (.all0 x p) (.all0 x q)) :=
  Derives.mp (.ax (.all0Dist x p q) trivial trivial) (.gen0 x d)
private theorem shift (x : Nat) (a b : Form) :
    D [] (.iff (.ex0 x (.and a b)) (.neg (.all0 x (.imp a (.neg b))))) :=
  iffIntro ((under []).contrapos (allMap x (hilbert.dni (.imp a (.neg b)))))
    ((under []).contrapos (allMap x (hilbert.dne (.imp a (.neg b)))))
theorem unpack {i u : Term} (h : D Γ (Has i u)) : D Γ (witness i u) :=
  mp ((under Γ).iff_mpr (lift (shift 8 (.lt (v 8) (bound i)) (pairFormula (v 8) u i)))) (right h)

theorem pack {i u : Term} (h : D Γ (.lt u (bound i))) (e : D Γ (witness i u)) :
    D Γ (Has i u) :=
  pair h (mp ((under Γ).iff_mp (lift (shift 8 (.lt (v 8) (bound i)) (pairFormula (v 8) u i)))) e)

private theorem addS (a b : Term) :
    D Γ (.eq (.add a (.succ b)) (.succ (.add a b))) :=
  lift (.ax (.pa4 a b) trivial trivial)
private theorem boundGrowth (i : Term) :
    D Γ (.eq (bound (.succ i)) (.succ (.succ (bound i)))) :=
  congrSucc (eqTrans (lift (succ_add _ _)) (congrSucc (addS i i)))

theorem growLt {a i : Term} (h : D Γ (.lt a (bound i))) :
    D Γ (.lt a (bound (.succ i))) :=
  mp (ltRwRight _ (eqSymm (boundGrowth i))) (ltSuccRight (ltSuccRight h))

theorem growSucc {a i : Term} (h : D Γ (.lt a (bound i))) :
    D Γ (.lt (.succ a) (bound (.succ i))) :=
  mp (ltRwRight _ (eqSymm (boundGrowth i))) (ltSuccRight (ltSuccCongr h))

theorem zeroBound (i : Term) : D Γ (.lt .zero (bound i)) :=
  mp (ltRwRight _ (congrSucc (lift (zero_add (.add i i)))))
    (lift (ltAddSucc .zero (.add i i)))

theorem moveY {a y w z : Term} (p : D Γ (pairFormula a y z))
    (e : D Γ (.eq y w)) : D Γ (pairFormula a w z) := by
  have s := congrAddRight a e
  exact eqTrans p (congrAdd (congrMul s (congrSucc s)) (congrAdd e e))

private theorem basePair : D Γ (pairFormula .zero .zero .zero) := by
  have z : D Γ (.eq (.add .zero .zero) .zero) := lift (zero_add .zero)
  have m : D Γ (.eq (.mul (.add .zero .zero) (.succ (.add .zero .zero))) .zero) :=
    eqTrans (congrMul z (congrSucc z)) (lift (zero_mul (.succ .zero)))
  exact eqTrans z (eqSymm (eqTrans (congrAdd m z) z))

theorem base {u : Term} (e : D Γ (.eq .zero u))
    (hi : 8∉u.vars) : D Γ (Has .zero u) := by
  apply pack (mp (ltRwLeft _ e) (zeroBound .zero))
  have p := moveY basePair e
  apply ex0Intro (s:=.zero) (safeNumZero _ _)
  simpa [Form.and,Form.subst0,Term.subst,pairFormula,bound,term_subst_of_not_mem _ _ _ hi]
    using (pair (zeroBound .zero) p)

def old := Has (v 4) (v 18)
def new := Has (.succ (v 4)) (v 19)
def tri := triangleFormula (.succ (v 18)) (v 5)
def reply := Form.or
  (.and (.eq (v 5) (.succ (v 4))) (.eq (v 19) .zero))
  (.and (.neg (.eq (v 5) (.succ (v 4)))) (.eq (v 19) (.succ (v 18))))

theorem stepArithmetic : D [] (.imp old (.imp tri (.imp reply new))) := by
  apply assumeF
  intro prev
  apply assumeF
  intro tt
  apply assumeF
  intro rr
  have ex : D [old,tri,reply] (witness (v 4) (v 18)) := unpack (more reply (more tri prev))
  apply obtainEx ex (by decide) (by decide)
  intro row
  let B := Form.and (.lt (v 8) (bound (v 4))) (pairFormula (v 8) (v 18) (v 4))
  let Δ := [old,tri,reply,B]
  have p : D Δ (pairFormula (v 8) (v 18) (v 4)) := right row
  have pBound : D Δ (.lt (v 8) (bound (v 4))) := left row
  have triLaw : D Δ tri := more B (more reply tt)
  have valBound : D Δ (.lt (v 18) (bound (v 4))) := left (more B (more reply (more tri prev)))
  have criterion : D Δ (.iff (.eq (v 5) (.succ (v 4))) (.eq (v 8) .zero)) :=
    resetCriterion p triLaw
  apply byOr (more _ rr)
  · let R := Form.and (.eq (v 5) (.succ (v 4))) (.eq (v 19) .zero)
    have rs : D (Δ++[R]) R := hyp (by simp)
    have zero := mp ((under _).iff_mp (more _ criterion)) (left rs)
    have out := moveY (reset (more _ p) zero) (eqSymm (right rs))
    apply pack (mp (ltRwLeft _ (eqSymm (right rs))) (zeroBound (.succ (v 4))))
    apply ex0Intro (s:=.succ (v 18)) (safe rfl)
    exact pair (growSucc (more _ valBound)) out
  · let R := Form.and (.neg (.eq (v 5) (.succ (v 4)))) (.eq (v 19) (.succ (v 18)))
    have rs : D (Δ++[R]) R := hyp (by simp)
    have nz := mp ((under _).contrapos ((under _).iff_mpr (more _ criterion))) (left rs)
    apply byOr (lift (natCases (v 8) 9 (by decide)))
    · exact absurdTo (more _ nz) (hyp (by simp))
    · let E := Form.ex0 9 (.eq (v 8) (.succ (v 9)))
      let F := Form.eq (v 8) (.succ (v 9))
      let Θ := Δ++[R,E,F]
      have de : D (Δ++[R,E]) E := hyp (by simp)
      apply obtainEx de (by decide) (by decide)
      intro scr
      have rd : D Θ (.eq (.succ (v 18)) (v 19)) := eqSymm (more F (more E (right rs)))
      have out := moveY (PairStep.advance (more _ (more _ (more _ p))) scr) rd
      have small : D Θ (.lt (v 9) (.succ (v 9))) := ltSuccFromEq (eqRefl (v 9))
      have b := mp (ltRwRight _ (eqSymm scr)) small
      have aBound := growLt (ltTrans b (more _ (more _ (more _ pBound))))
      apply pack (mp (ltRwLeft _ rd) (growSucc (more _ (more _ (more _ valBound)))))
      apply ex0Intro (s:=v 9) (safe rfl)
      exact pair aBound out

#print axioms stepArithmetic
#print axioms base
end Ground.Tuple.Edge.SecondInvariant

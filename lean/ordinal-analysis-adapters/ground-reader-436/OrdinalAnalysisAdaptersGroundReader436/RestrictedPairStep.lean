import OrdinalAnalysisAdaptersGroundReader436.RestrictedPairUnique
import OrdinalAnalysisAdaptersGroundReader436.RestrictedTraceArithmetic
/-! Actual restricted arithmetic for the pair successor recurrence. -/
set_option autoImplicit false
set_option maxHeartbeats 3000000
namespace Ground.Tuple.Edge.PairStep
open L2Logic.L2 L2Logic.RCA0 L2Logic.RCA0.Context LogicCommon.Hilbert
open L2Logic.CodedOmega (pairFormula)
open PALogic.Spec.PA (Term)
variable {Γ : List Form}

private theorem addS (a b : Term) : D Γ (.eq (.add a (.succ b)) (.succ (.add a b))) :=
  lift (.ax (.pa4 a b) trivial trivial)

private theorem addZ (a : Term) : D Γ (.eq (.add a .zero) a) :=
  lift (.ax (.pa3 a) trivial trivial)

private theorem double (t : Term) :
    D Γ (.eq (.add (.succ t) (.succ t)) (.succ (.succ (.add t t)))) :=
  eqTrans (lift (succ_add _ _)) (congrSucc (addS t t))

private theorem twice (a b : Term) :
    D Γ (.eq (.add a (.succ (.succ b))) (.succ (.succ (.add a b)))) :=
  eqTrans (addS a _) (congrSucc (addS a _))

private def prod (a : Term) := Term.mul a (.succ a)

private theorem sameProd {a b : Term} (h : D Γ (.eq a b)) :
    D Γ (.eq (prod a) (prod b)) := congrMul h (congrSucc h)

private theorem grow (y : Term) :
    D Γ (.eq (prod (.succ y)) (.succ (.succ (.add (prod y) (.add y y))))) := by
  have expand : D Γ (.eq (.mul y (.succ (.succ y))) (.add (prod y) y)) :=
    lift (.ax (.pa6 y (.succ y)) trivial trivial)
  exact eqTrans (lift (succMul y (.succ (.succ y))))
    (eqTrans (congrAddLeft _ expand)
      (eqTrans (twice _ _) (congrSucc (congrSucc (lift (addAssoc (prod y) y y))))))

/-- The last entry on a Cantor diagonal advances to the next diagonal. -/
theorem reset {x y z : Term} (h : D Γ (pairFormula x y z)) (zero : D Γ (.eq x .zero)) :
    D Γ (pairFormula (.succ y) .zero (.succ z)) := by
  have sum := eqTrans (congrAddLeft y zero) (lift (zero_add y))
  have old := eqTrans h (congrAddLeft (.add y y) (sameProd sum))
  have new : D Γ (.eq (.add (prod (.add (.succ y) .zero)) (.add .zero .zero))
      (prod (.succ y))) := eqTrans (congrAdd (sameProd (addZ _)) (addZ _)) (addZ _)
  exact eqTrans (double z) (eqTrans (congrSucc (congrSucc old))
    (eqSymm (eqTrans new (grow y))))

/-- Away from the last entry the sum of both coordinates stays fixed. -/
theorem advance {x y z a : Term} (h : D Γ (pairFormula x y z))
    (e : D Γ (.eq x (.succ a))) : D Γ (pairFormula a (.succ y) (.succ z)) := by
  have sum := eqTrans (congrAddLeft y e) (eqTrans (lift (succ_add _ _)) (eqSymm (addS a y)))
  have old := eqTrans h (congrAddLeft (.add y y) (sameProd sum))
  have new := eqTrans (congrAddRight (prod (.add a (.succ y))) (double (Γ:=Γ) y)) (twice _ _)
  exact eqTrans (double z) (eqTrans (congrSucc (congrSucc old)) (eqSymm new))

private theorem succEq {a b : Term} (e : D Γ (.eq (.succ a) (.succ b))) :
    D Γ (.eq a b) := mp (lift (.ax (.pa2 a b) trivial trivial)) e

private theorem zeroSum (y : Term) :
    D Γ (.eq (.add (prod (.add .zero y)) (.add y y))
      (.add (prod y) (.add y y))) :=
  congrAddLeft _ (sameProd (lift (zero_add y)))

/-- Exact branch decision: the new triangle index equals the successor
of the old code exactly at the last entry of the old diagonal. -/
theorem resetCriterion {x y i A : Term}
    (h : D Γ (pairFormula x y i))
    (tri : D Γ (triangleFormula (.succ y) A)) :
    D Γ (.iff (.eq A (.succ i)) (.eq x .zero)) := by
  apply iffIntro
  · apply Ground.Tuple.Edge.TraceArithmetic.assumeF
    intro e
    have t := eqTrans (congrAdd e e) (double i)
    have z := eqTrans (eqSymm t) (eqTrans (more _ tri) (grow y))
    have old := succEq (succEq z)
    have pair0 : D (Γ++[.eq A (.succ i)]) (pairFormula .zero y i) :=
      eqTrans old (eqSymm (zeroSum y))
    exact left (pairUnique (more _ h) pair0)
  · apply Ground.Tuple.Edge.TraceArithmetic.assumeF
    intro e
    have sum := eqTrans (congrAddLeft y e) (lift (zero_add y))
    have old := eqTrans (more _ h) (congrAddLeft (.add y y) (sameProd sum))
    exact doubleInject (eqTrans (more _ tri)
      (eqTrans (grow y) (eqTrans (congrSucc (congrSucc (eqSymm old))) (eqSymm (double i)))))

#print axioms reset
#print axioms advance
#print axioms resetCriterion
end Ground.Tuple.Edge.PairStep

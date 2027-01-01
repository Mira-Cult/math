import OrdinalAnalysisAdaptersGroundReader436.RestrictedSubtractionGraph

/-! The arithmetic step that turns two literal truncated-subtraction
output laws and an addition output law into the exact zero-distance
test, with no assumption of graph functionality or model truth. -/
set_option autoImplicit false
set_option maxHeartbeats 3000000
namespace Ground.Tuple.Edge.DistanceArithmetic
open L2Logic.L2 L2Logic.RCA0 L2Logic.RCA0.Context LogicCommon.Hilbert
open PALogic.Spec.PA (Term)
open PALogic.PAControls (freshVar freshVar_not_mem)
open Ground.Tuple.Edge.TraceArithmetic (natSplit assumeF safe replace)
open Ground.Tuple.Edge.SubtractionGraph (minusSpec)
variable {Γ : List Form}

/-- Syntactic equation of two natural terms adding to zero. -/
theorem sumZero {a b : Term} (h : D Γ (.eq (.add a b) .zero)) :
    D Γ (.and (.eq a .zero) (.eq b .zero)) := by
  let z := freshVar (a.vars++b.vars++Γ.flatMap Form.freeNumVars)
  have fresh : z∉a.vars ∧ z∉b.vars ∧ z∉Γ.flatMap Form.freeNumVars := by
    simpa [z,List.mem_append,not_or] using freshVar_not_mem (a.vars++b.vars++Γ.flatMap Form.freeNumVars)
  apply natSplit (t:=a) z
    ⟨fresh.1,fresh.2.2,by simp [Form.and,Form.freeNumVars,Term.vars,fresh.1,fresh.2.1]⟩
  · intro ha
    have e := eqTrans (congrAddLeft b ha) (lift (zero_add b))
    exact pair ha (eqTrans (eqSymm e) (more _ h))
  · intro ha
    have e := eqTrans (congrAddLeft b ha) (lift (succ_add (.var z) b))
    exact absurdTo (lift (.ax (.pa1 (.add (.var z) b)) trivial trivial))
      (eqTrans (eqSymm e) (more _ h))

theorem mutualLeEqual {a b : Term}
    (l : D Γ (.lt a (.succ b))) (r : D Γ (.lt b (.succ a))) : D Γ (.eq a b) := by
  apply byOr (lift (ltTrichotomy a b))
  · have e : D (Γ++[Form.lt a b]) (.lt a b) := hyp (by simp)
    exact absurdTo (notLtSelf a) (ltBelow e (more _ r))
  · apply byOr (hyp (p:=.or (.eq a b) (.lt b a)) (by simp))
    · exact hyp (by simp)
    · have e : D (Γ++[Form.or (.eq a b) (.lt b a)]++[Form.lt b a]) (.lt b a) := hyp (by simp)
      exact absurdTo (notLtSelf b) (ltBelow e (more _ (more _ l)))

theorem minusZeroOfEqual {i b u : Term}
    (h : D Γ (minusSpec i b u)) (e : D Γ (.eq b i)) : D Γ (.eq u .zero) := by
  let z := freshVar (u.vars++Γ.flatMap Form.freeNumVars)
  have fresh : z∉u.vars ∧ z∉Γ.flatMap Form.freeNumVars := by
    simpa [z] using freshVar_not_mem (u.vars++Γ.flatMap Form.freeNumVars)
  apply natSplit (t:=u) z
    ⟨fresh.1,fresh.2,by simp [Form.freeNumVars,Term.vars,fresh.1]⟩
  · exact fun h => h
  · intro succ
    have nz : D (Γ++[Form.eq u (.succ (.var z))]) (.neg (.eq u .zero)) :=
      replace (eqSymm succ) (.neg (.eq (.var 99) .zero)) trivial trivial
        (lift (.ax (.pa1 (.var z)) trivial trivial))
    have pos := mp (right (more _ h)) nz
    have eq := eqTrans (eqTrans (eqSymm pos) (more _ e))
      (eqSymm (lift (.ax (.pa3 i) trivial trivial)))
    exact addCancelLeft eq

/-- Actual zero-distance arithmetic consequence, parameterized only by
the independent local graph output specifications verified separately. -/
theorem distanceZero {a b u v w : Term}
    (ab : D Γ (minusSpec b a u)) (ba : D Γ (minusSpec a b v))
    (sum : D Γ (.eq w (.add u v))) (z : D Γ (.eq w .zero)) :
    D Γ (.eq a b) := by
  have uv := sumZero (eqTrans (eqSymm sum) z)
  exact mutualLeEqual (mp (left ab) (left uv)) (mp (left ba) (right uv))

theorem distanceOfEqual {a b u v w : Term}
    (ab : D Γ (minusSpec b a u)) (ba : D Γ (minusSpec a b v))
    (sum : D Γ (.eq w (.add u v))) (e : D Γ (.eq a b)) :
    D Γ (.eq w .zero) := by
  have u0 := minusZeroOfEqual ab e
  have v0 := minusZeroOfEqual ba (eqSymm e)
  exact eqTrans sum (eqTrans (congrAdd u0 v0) (lift (.ax (.pa3 .zero) trivial trivial)))

#print axioms sumZero
#print axioms distanceZero
#print axioms distanceOfEqual
end Ground.Tuple.Edge.DistanceArithmetic

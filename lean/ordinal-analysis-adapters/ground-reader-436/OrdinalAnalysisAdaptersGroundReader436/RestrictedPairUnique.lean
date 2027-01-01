import OrdinalAnalysisAdaptersGroundReader436.RestrictedPairOrder
import OrdinalAnalysisAdaptersGroundReader436.TupleMinimum
/-! Uniqueness of the exact Cantor diagonal formula in the restricted
arithmetic calculus, with no induction beyond quantifier-free formulas. -/
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false
namespace L2Logic.RCA0.Context
open L2Logic.L2 LogicCommon.Hilbert PALogic.PAControls
open PALogic.Spec.PA (Term)
variable {Γ : List Form}

private theorem addS (a b : Term) :
    D Γ (.eq (.add a (.succ b)) (.succ (.add a b))) :=
  lift (.ax (.pa4 a b) trivial trivial)

private def prod (a : Term) := Term.mul a (.succ a)
private theorem sameProd {a b : Term} (h : D Γ (.eq a b)) :
    D Γ (.eq (prod a) (prod b)) := congrMul h (congrSucc h)

private theorem grow (y : Term) :
    D Γ (.eq (prod (.succ y)) (.succ (.succ (.add (prod y) (.add y y))))) := by
  have expand : D Γ (.eq (.mul y (.succ (.succ y))) (.add (prod y) y)) :=
    lift (.ax (.pa6 y (.succ y)) trivial trivial)
  exact eqTrans (lift (succMul y (.succ (.succ y))))
    (eqTrans (congrAddLeft _ expand)
      (eqTrans (eqTrans (addS _ _) (congrSucc (addS _ _)))
        (congrSucc (congrSucc (lift (addAssoc (prod y) y y))))))

private theorem prodNext (a : Term) : D Γ (.lt (prod a) (prod (.succ a))) := by
  have h : D Γ (.lt (prod a) (.succ (.add (prod a) (.add a a)))) :=
    lift (ltAddSucc (prod a) (.add a a))
  exact mp (ltRwRight _ (eqSymm (grow a))) (ltSuccRight h)

private theorem prodStrictImpl (a b : Term) :
    Derives false (.imp (.lt a b) (.lt (prod a) (prod b))) := by
  let x := freshVar a.vars
  have hx : x ∉ a.vars := freshVar_not_mem _
  let P (v : Term) := Form.imp (.lt a v) (.lt (prod a) (prod v))
  apply qfInductionAt P x b
  · trivial
  · intro w; trivial
  · intro w; simp [P,prod,Form.subst0,Term.subst,term_subst_of_not_mem a x w hx]
  · apply introImp (Γ := [])
    exact absurdTo (lift (.ax (.ltZero a) trivial trivial)) (hyp (by simp))
  · let u := Term.var x
    let Δ := [P u,Form.lt a (.succ u)]
    apply introImp
    change D Δ _
    have h : D Δ (.lt a (.succ u)) := hyp (by simp [Δ])
    have cases := mp ((under Δ).iff_mp (lift (.ax (.ltSucc a u) trivial trivial))) h
    apply byOr cases
    · have ih : D (Δ ++ [Form.lt a u]) (P u) := hyp (by simp [Δ])
      exact ltTrans (mp ih (hyp (by simp))) (prodNext u)
    · have e : D (Δ ++ [Form.eq a u]) (.eq a u) := hyp (by simp)
      exact mp (ltRwLeft _ (eqSymm (sameProd e))) (prodNext u)

theorem prodStrict {a b : Term} (h : D Γ (.lt a b)) :
    D Γ (.lt (prod a) (prod b)) := mp (lift (prodStrictImpl a b)) h

private theorem fourSwap (a b : Term) :
    D Γ (.eq (.add (.add a b) (.add a b)) (.add (.add b b) (.add a a))) := by
  have h₁ : D Γ (.eq (.add (.add a b) (.add a b))
          (.add a (.add b (.add a b)))) := lift (addAssoc a b (.add a b))
  have h₂ : D Γ (.eq (.add b (.add a b)) (.add (.add b b) a)) :=
        eqTrans (congrAddRight b (lift (addComm a b))) (eqSymm (lift (addAssoc b b a)))
  have h₃ := eqTrans h₁ (congrAddRight a h₂)
  exact eqTrans h₃ (eqTrans (lift (addComm a (.add (.add b b) a)))
        (lift (addAssoc (.add b b) a a)))

private def rhs (a b : Term) := Term.add (prod (.add a b)) (.add b b)

theorem upper (a b : Term) : D Γ (.lt (rhs a b) (prod (.succ (.add a b)))) := by
  have swap : D Γ (.eq (.add (prod (.add a b)) (.add (.add a b) (.add a b)))
      (.add (rhs a b) (.add a a))) :=
    eqTrans (congrAddRight _ (fourSwap a b)) (eqSymm (lift (addAssoc _ _ _)))
  have e := eqTrans (grow (.add a b)) (congrSucc (congrSucc swap))
  exact mp (ltRwRight _ (eqSymm e)) (ltSuccRight (lift (ltAddSucc (rhs a b) (.add a a))))

private theorem lower (a b : Term) : D Γ (.neg (.lt (rhs a b) (prod (.add a b)))) := by
  have e : D Γ (.eq (rhs a b) (.add (.add b b) (prod (.add a b)))) :=
    lift (addComm (prod (.add a b)) (.add b b))
  exact mp ((under Γ).contrapos (ltRwLeft _ e)) (lift (ltAddImpossible (.add b b) (prod (.add a b))))

/-- A smaller diagonal has smaller doubled code than every entry of a
larger diagonal, regardless of the second coordinate. -/
theorem diagonalSeparated {a b c d : Term} (h : D Γ (.lt (.add a b) (.add c d))) :
    D Γ (.neg (.eq (rhs a b) (rhs c d))) := by
  refine mp ((under Γ).contrapos (q:=.lt (rhs c d) (prod (.add c d))) ?_) (lower c d)
  apply introImp
  let s := Term.add a b
  let t := Term.add c d
  let E := Form.eq (rhs a b) (rhs c d)
  let Δ := Γ ++ [E]
  have same : D Δ E := hyp (by simp [Δ])
  have u : D Δ (.lt s t) := more _ h
  have less : D Δ (.lt (rhs a b) (prod (.succ s))) := upper a b
  apply byOr (lift (ltTrichotomy (.succ s) t))
  · let Δ' := Δ ++ [Form.lt (.succ s) t]
    have p : D Δ' (.lt (.succ s) t) := hyp (by simp [Δ'])
    exact mp (ltRwLeft _ (more _ same)) (ltTrans (more _ less) (prodStrict p))
  · apply byOr (hyp (p:=.or (.eq (.succ s) t) (.lt t (.succ s))) (by simp))
    · have p : D (Δ ++ [Form.or (.eq (.succ s) t) (.lt t (.succ s))] ++ [Form.eq (.succ s) t]) (.eq (.succ s) t) := hyp (by simp)
      exact mp (ltRwLeft _ (more _ (more _ same)))
        (mp (ltRwRight _ (sameProd p)) (more _ (more _ less)))
    · have p : D (Δ ++ [Form.or (.eq (.succ s) t) (.lt t (.succ s))] ++ [Form.lt t (.succ s)]) (.lt t (.succ s)) := hyp (by simp)
      have q := mp ((under _).iff_mp (lift (.ax (.ltSucc t s) trivial trivial))) p
      apply byOr q
      · have v : D (Δ ++ [Form.or (.eq (.succ s) t) (.lt t (.succ s))] ++ [Form.lt t (.succ s)] ++ [Form.lt t s]) (.lt t s) := hyp (by simp)
        exact absurdTo (notLtSelf s) (ltTrans (more _ (more _ (more _ u))) v)
      · have v : D (Δ ++ [Form.or (.eq (.succ s) t) (.lt t (.succ s))] ++ [Form.lt t (.succ s)] ++ [Form.eq t s]) (.eq t s) := hyp (by simp)
        exact absurdTo (notLtSelf s)
          (mp (ltRwRight s v) (more _ (more _ (more _ u))))

theorem sameDiagonal {a b c d : Term} (h : D Γ (.eq (rhs a b) (rhs c d))) :
    D Γ (.eq (.add a b) (.add c d)) := by
  apply byOr (lift (ltTrichotomy (.add a b) (.add c d)))
  · exact absurdTo (diagonalSeparated (hyp (by simp))) (more _ h)
  · apply byOr (hyp (p:=.or (.eq (.add a b) (.add c d)) (.lt (.add c d) (.add a b))) (by simp))
    · exact hyp (by simp)
    · exact absurdTo (diagonalSeparated (hyp (by simp))) (eqSymm (more _ (more _ h)))

private theorem doubleStrict {a b : Term} (h : D Γ (.lt a b)) :
    D Γ (.lt (.add a a) (.add b b)) := by
  have q := ltAddBoth h a
  have r := ltAddBoth h b
  exact ltTrans (mp (ltRwRight _ (lift (addComm b a))) q) r

theorem doubleInject {a b : Term} (h : D Γ (.eq (.add a a) (.add b b))) :
    D Γ (.eq a b) := by
  apply byOr (lift (ltTrichotomy a b))
  · have p : D (Γ ++ [Form.lt a b]) (.lt a b) := hyp (by simp)
    exact absurdTo (notLtSelf (.add a a))
      (mp (ltRwRight _ (eqSymm (more _ h))) (doubleStrict p))
  · apply byOr (hyp (p:=.or (.eq a b) (.lt b a)) (by simp))
    · exact hyp (by simp)
    · have p : D (Γ ++ [Form.or (.eq a b) (.lt b a)] ++ [Form.lt b a]) (.lt b a) := hyp (by simp)
      exact absurdTo (notLtSelf (.add b b))
        (mp (ltRwRight _ (more _ (more _ h))) (doubleStrict p))

/-- Literal uniqueness of the original coded Cantor pairing formula. -/
theorem pairUnique {a b c d z : Term}
    (h : D Γ (L2Logic.CodedOmega.pairFormula a b z))
    (j : D Γ (L2Logic.CodedOmega.pairFormula c d z)) :
    D Γ (.and (.eq a c) (.eq b d)) := by
  have e : D Γ (.eq (rhs a b) (rhs c d)) := eqTrans (eqSymm h) j
  have s := sameDiagonal e
  have yy : D Γ (.eq (.add b b) (.add d d)) :=
    addCancelLeft (eqTrans e (congrAddLeft _ (eqSymm (sameProd s))))
  have bd := doubleInject yy
  have ac := mp (lift (addCancelRight a c b))
    (eqTrans s (congrAddRight c (eqSymm bd)))
  exact pair ac bd

/-- The code is also uniquely determined by its two coordinates. -/
theorem codeUnique {a b z w : Term}
    (h : D Γ (L2Logic.CodedOmega.pairFormula a b z))
    (j : D Γ (L2Logic.CodedOmega.pairFormula a b w)) :
    D Γ (.eq z w) := doubleInject (eqTrans h (eqSymm j))

private abbrev vv := Term.var
private def triAt (s u : Term) : Form := .eq (.add u u) (prod s)
private def triExists (s : Term) : Form := .ex0 21 (triAt s (vv 21))
private theorem safeB {x : Nat} {t : Term} {f : Form}
    (h : L2Logic.ACA0.safe0 x t f = true) : SafeSubst0 x t f :=
  (L2Logic.ACA0.safe0_exact _ _ _).mp h

private theorem doubleSucc (t : Term) :
    D Γ (.eq (.add (.succ t) (.succ t)) (.succ (.succ (.add t t)))) :=
  eqTrans (lift (succ_add _ _)) (congrSucc (addS t t))

private theorem triZero : D [] (triExists .zero) := by
  apply ex0Intro (s:=.zero) (safeB rfl)
  exact eqTrans (lift (.ax (.pa3 .zero) trivial trivial)) (eqSymm (lift (zero_mul _)))

private theorem triNext : D [triExists (vv 20)] (triExists (.succ (vv 20))) := by
  let P := triExists (vv 20)
  let E := triAt (vv 20) (vv 21)
  let Δ := [P,E]
  apply ex0Elim (show D [P] P from hyp List.mem_cons_self) _ _ (by decide)
  · have old : D Δ E := hyp (by simp [Δ])
    have swap : D Δ (.eq (.add (.add (vv 21) (vv 20)) (.add (vv 21) (vv 20)))
        (.add (.add (vv 21) (vv 21)) (.add (vv 20) (vv 20)))) :=
      eqTrans (fourSwap _ _) (lift (addComm _ _))
    have next : D Δ (triAt (.succ (vv 20)) (.succ (.add (vv 21) (vv 20)))) :=
      eqTrans (doubleSucc _) (eqTrans
        (congrSucc (congrSucc (eqTrans swap (congrAddLeft _ old))))
        (eqSymm (grow _)))
    exact ex0Intro (s:=.succ (.add (vv 21) (vv 20))) (safeB rfl) next
  · intro f h
    obtain rfl:=List.mem_singleton.mp h
    decide

/-- Literal arithmetic invariant for the triangle recurrence. -/
def triangleFormula (i u : Term) : Form := .eq (.add u u) (prod i)

theorem triangleBase {u : Term} (h : D Γ (.eq .zero u)) :
    D Γ (triangleFormula .zero u) := by
  exact eqTrans (congrAdd (eqSymm h) (eqSymm h))
    (eqTrans (lift (.ax (.pa3 .zero) trivial trivial)) (eqSymm (lift (zero_mul _))))

theorem triangleAdvance {i u w : Term}
    (old : D Γ (triangleFormula i u))
    (step : D Γ (.eq (.succ (.add u i)) w)) :
    D Γ (triangleFormula (.succ i) w) := by
  have swap : D Γ (.eq (.add (.add u i) (.add u i)) (.add (.add u u) (.add i i))) :=
    eqTrans (fourSwap _ _) (lift (addComm _ _))
  exact eqTrans (congrAdd (eqSymm step) (eqSymm step))
    (eqTrans (doubleSucc _) (eqTrans
      (congrSucc (congrSucc (eqTrans swap (congrAddLeft _ old))))
      (eqSymm (grow _))))

#print axioms triangleBase
#print axioms triangleAdvance

/-- The literal doubled-triangle equation has an internal witness for
every number, proved by a single prenex Σ₁ induction instance. -/
theorem triangleExists : Derives false (.all0 20 (triExists (vv 20))) :=
  ind (Γ:=[]) (x:=20) (p:=triExists (vv 20)) ((sigmaExact _).mp rfl)
    (safeB rfl) (safeB rfl) triZero triNext (by simp)

/-- Every pair has a code in the actual polynomial formula, not merely a
host-level Cantor pairing function. -/
theorem codeTotal : Derives false (.all0 6 (.all0 7
    (.ex0 8 (L2Logic.CodedOmega.pairFormula (vv 6) (vv 7) (vv 8))))) := by
  change D [] (.all0 6 (.all0 7 (.ex0 8 (L2Logic.CodedOmega.pairFormula (vv 6) (vv 7) (vv 8)))))
  apply gen0 _ (by simp)
  apply gen0 _ (by simp)
  let s := Term.add (vv 6) (vv 7)
  have witness : D [] (triExists s) := all0Elim (lift triangleExists) s (safeB rfl)
  apply ex0Elim witness _ _ (by decide)
  · let Δ := [triAt s (vv 21)]
    have w : D Δ (triAt s (vv 21)) := hyp (by simp [Δ])
    have swap : D Δ (.eq (.add (.add (vv 21) (vv 7)) (.add (vv 21) (vv 7)))
        (.add (.add (vv 21) (vv 21)) (.add (vv 7) (vv 7)))) :=
      eqTrans (fourSwap _ _) (lift (addComm _ _))
    have ok : D Δ (L2Logic.CodedOmega.pairFormula (vv 6) (vv 7) (.add (vv 21) (vv 7))) :=
      eqTrans swap (congrAddLeft _ w)
    exact ex0Intro (s:=.add (vv 21) (vv 7)) (safeB rfl) ok
  · simp

#print axioms codeUnique
#print axioms triangleExists
#print axioms codeTotal
#print axioms pairUnique
end L2Logic.RCA0.Context

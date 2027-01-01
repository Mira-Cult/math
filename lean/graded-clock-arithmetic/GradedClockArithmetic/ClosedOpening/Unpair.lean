import GradedClockArithmetic.ClosedOpening.Diagonal

/-!
# Reconstruction of a code from both primitive recursive projections

Search terms · Cantor diagonal | unpair | primitive recursion | projection
graph | strictly decreasing word tail | object induction

The induction formula is the graph of the composition of the actual
programs. At a diagonal endpoint the second coordinate resets. In the
interior, monotonicity of the triangular numbers excludes this reset.
The input may be any term of the object calculus.
-/
set_option autoImplicit false
namespace Aperture.Graded.Port.Numerical.ProgramLaws
open L2Logic L2Logic.ACA0.Context L2Logic.ACA0.PRWellFoundedness
open PALogic.Spec.PA PALogic.PAControls PALogic.PRRepresentation
open Aperture.Bridge Aperture.Code LogicCommon.Hilbert

variable {T : L2.Form → Prop} {Γ : List L2.Form} {i x y a b : Term}

abbrev unaryTerms (t : Term) : Fin 1 → Term := Fin.cases t Fin.elim0

private theorem extend {p : L2.Form} {Δ : List L2.Form} (h : D T Γ p) :
    D T (Γ ++ Δ) p := weaken h fun _ hq => List.mem_append_left _ hq

private theorem last {p : L2.Form} : D T (Γ ++ [p]) p :=
  hyp (List.mem_append_right _ (List.mem_singleton_self _))

private theorem replaceArg {p : PR 1} (e : D T Γ (.eq x y)) (hx : D T Γ (graph p (unaryTerms x) a)) :
    D T Γ (graph p (unaryTerms y) a) :=
  graphEqArgs p (unaryTerms x) (unaryTerms y) a (fun j => Fin.cases e (fun k => Fin.elim0 k) j) hx

private theorem selfBound (x : Term) : D T Γ (.neg (.lt x x)) :=
  mp ((under T Γ).iff_mp (minusGraphZero x x)) (minusGraphSelf x)

private abbrev advance : PR 2 :=
  eqIf (one triangle (inc (.proj 0))) (inc (.proj 1)) .zero (inc (.proj 0))
private abbrev slide : PR 2 :=
  chooseZero (one second (inc (.proj 1))) (inc (one second (.proj 1))) (one pred (.proj 0))

theorem firstZero : D T Γ (graph first (unaryTerms .zero) .zero) :=
  graphRecZeroIntro .zero slide Fin.elim0 .zero (eqRefl _)

theorem secondZero : D T Γ (graph second (unaryTerms .zero) .zero) :=
  graphRecZeroIntro .zero advance Fin.elim0 .zero (eqRefl _)

private theorem here (x y : Term) :
    D T Γ (graph (.proj 0) (pairTerms x y) x) := eqRefl _
private theorem there (x y : Term) :
    D T Γ (graph (.proj 1) (pairTerms x y) y) := eqRefl _

theorem secondReset (h : D T Γ (graph second (unaryTerms i) y))
    (v : D T Γ (graph triangle (unaryTerms (.succ y)) (.succ i))) :
    D T Γ (graph second (unaryTerms (.succ i)) .zero) := by
  apply graphRecSuccIntro .zero advance Fin.elim0 i y .zero h
  have g := eqGuard (oneGraph (incValue (here y i)) v) (incValue (there y i))
  have z := mp ((under T Γ).iff_mpr g) (eqRefl _)
  exact mp ((under T Γ).iff_mpr (chooseZeroBranch .zero (inc (.proj 0)) .zero z)) (eqRefl _)

theorem secondAdvance (h : D T Γ (graph second (unaryTerms i) y))
    (v : D T Γ (graph triangle (unaryTerms (.succ y)) b))
    (ne : D T Γ (.neg (.eq b (.succ i)))) :
    D T Γ (graph second (unaryTerms (.succ i)) (.succ y)) := by
  apply graphRecSuccIntro .zero advance Fin.elim0 i y (.succ y) h
  have g := eqGuard (oneGraph (incValue (here y i)) v) (incValue (there y i))
  have z := mp ((under T Γ).contrapos ((under T Γ).iff_mp g)) ne
  exact mp ((under T Γ).iff_mpr (chooseNonzeroBranch .zero (inc (.proj 0)) (.succ y) z))
    (incValue (here y i))

theorem firstReset (hx : D T Γ (graph first (unaryTerms i) x))
    (hy : D T Γ (graph second (unaryTerms i) y))
    (h : D T Γ (graph second (unaryTerms (.succ i)) .zero)) :
    D T Γ (graph first (unaryTerms (.succ i)) (.succ y)) := by
  apply graphRecSuccIntro .zero slide Fin.elim0 i x (.succ y) hx
  have z := oneGraph (incValue (there x i)) h
  exact mp ((under T Γ).iff_mpr
    (chooseZeroBranch (inc (one second (.proj 1))) (one pred (.proj 0)) (.succ y) z))
    (incValue (oneGraph (there x i) hy))

theorem firstSlide (hx : D T Γ (graph first (unaryTerms i) (.succ x)))
    (h : D T Γ (graph second (unaryTerms (.succ i)) (.succ y))) :
    D T Γ (graph first (unaryTerms (.succ i)) x) := by
  apply graphRecSuccIntro .zero slide Fin.elim0 i (.succ x) x hx
  have z := oneGraph (incValue (there (.succ x) i)) h
  exact mp ((under T Γ).iff_mpr
    (chooseSuccBranch (inc (one second (.proj 1))) (one pred (.proj 0)) x z))
    (oneGraph (here (.succ x) i) (predGraphSucc x))

private abbrev recombine : PR 1 := pair (one first (.proj 0)) (one second (.proj 0))

private theorem reconstruct (hx : D T Γ (graph first (unaryTerms i) x))
    (hy : D T Γ (graph second (unaryTerms i) y))
    (t : D T Γ (graph triangle (unaryTerms (.add x y)) a)) :
    D T Γ (graph recombine (unaryTerms i) (.add a y)) := by
  have e : D T Γ (graph (.proj 0) (unaryTerms i) i) := eqRefl _
  exact pairGraph (oneGraph e hx) (oneGraph e hy) t

private theorem reconstructZero : D T Γ (graph recombine (unaryTerms .zero) .zero) :=
  graphEqOutput recombine _ (lift (.ax (.pa3 .zero)))
    (reconstruct firstZero secondZero (replaceArg (eqSymm (lift (.ax (.pa3 .zero)))) triZero))

private theorem diagonalShift (x y : Term) :
    D T Γ (.eq (.add (.succ x) y) (.add x (.succ y))) :=
  eqTrans (liftPA (succ_add x y)) (eqSymm (lift (.ax (.pa4 x y))))

private theorem rightBound (x y : Term) : D T Γ (.neg (.lt (.add x y) y)) := by
  let H := under T Γ
  have k : D T Γ (.imp (.lt (.add x y) y) (.lt y y)) := introImp (ltAddElimRight last)
  exact H.mp (H.contrapos k) (selfBound y)

private theorem resetCase (hx : D T Γ (graph first (unaryTerms i) .zero))
    (hy : D T Γ (graph second (unaryTerms i) y))
    (ih : D T Γ (graph recombine (unaryTerms i) i)) :
    D T Γ (graph recombine (unaryTerms (.succ i)) (.succ i)) := by
  apply withGraphValue triangle (unaryTerms y) _ []
  intro z _ ht
  have t := replaceArg (eqSymm (liftPA (zero_add y))) ht
  have he := compileFunctional recombine _ _ _ _ (reconstruct (extend hx) (extend hy) t) (extend ih)
  have u := graphEqOutput triangle _ (congrSucc he) (triSucc ht)
  have r := secondReset (extend hy) u
  have l := firstReset (extend hx) (extend hy) r
  exact graphEqOutput recombine _ (lift (.ax (.pa3 (.succ i))))
    (reconstruct l r (replaceArg (eqSymm (lift (.ax (.pa3 (.succ y))))) u))

private theorem interiorCase (hx : D T Γ (graph first (unaryTerms i) (.succ x)))
    (hy : D T Γ (graph second (unaryTerms i) y))
    (ih : D T Γ (graph recombine (unaryTerms i) i)) :
    D T Γ (graph recombine (unaryTerms (.succ i)) (.succ i)) := by
  apply withGraphValue triangle (unaryTerms (.add x (.succ y))) _ []
  intro z _ ht
  have t := replaceArg (eqSymm (diagonalShift x y)) ht
  have he := compileFunctional recombine _ _ _ _ (reconstruct (extend hx) (extend hy) t) (extend ih)
  apply withGraphValue triangle (unaryTerms (.succ y)) _ []
  intro w _ hv
  have ge := triMonotone hv (extend ht) (rightBound x (.succ y))
  have lo := mp (ltRwRight (.var z) (congrSucc he)) (lift (ltAddSucc (.var z) y))
  have ne := mp ((under T _).contrapos (introImp (p:=L2.Form.eq (.var w) (.succ i))
    (mp (ltRwRight (.var z) (eqSymm last)) (extend (extend lo))))) ge
  have r := secondAdvance (extend (extend hy)) hv ne
  have l := firstSlide (extend (extend hx)) r
  exact graphEqOutput recombine _
    (eqTrans (lift (.ax (.pa4 (.var z) y))) (congrSucc (extend he))) (reconstruct l r (extend ht))

private theorem recombineStep (hx : D T Γ (graph first (unaryTerms i) x))
    (hy : D T Γ (graph second (unaryTerms i) y))
    (ih : D T Γ (graph recombine (unaryTerms i) i)) :
    D T Γ (graph recombine (unaryTerms (.succ i)) (.succ i)) := by
  let H := under T Γ
  refine H.mp (H.or_elim ?_ (H.or_elim ?_ (H.mp (H.ex_falso _ _)
    (lift (.ax (.ltZero x)))))) (lift (compareZeroLeft x))
  · exact introImp (resetCase (graphEqOutput first _ (eqSymm last) (extend hx))
      (extend hy) (extend ih))
  · apply introImp
    have l : D T (Γ ++ [.lt .zero x]) (.lt .zero x) := last
    apply withDifference l
    intro d
    have e : D T (Γ ++ [.lt .zero x] ++ [.eq x (.add .zero (.succ (.var d)))])
        (.eq x (.succ (.var d))) := eqTrans last (liftPA (zero_add _))
    exact interiorCase (graphEqOutput first _ e (extend (extend hx)))
      (extend (extend hy)) (extend (extend ih))

/-- Reconstruction after decoding. The induction predicate is a literal
graph of the composed PR terms, so it applies to nonstandard inputs. -/
theorem pairFirstSecond (i : Term) :
    D T Γ (graph (pair (one first (.proj 0)) (one second (.proj 0))) (unaryTerms i) i) := by
  have args (t : Term) : (fun j => (unaryTerms (.var 0) j).subst 0 t) = unaryTerms t := by
    funext j
    exact Fin.cases rfl (fun k => Fin.elim0 k) j
  have step : D T [] (.imp (graph recombine (unaryTerms (.var 0)) (.var 0))
      (graph recombine (unaryTerms (.succ (.var 0))) (.succ (.var 0)))) := by
    apply introImp
    apply withGraphValue first (unaryTerms (.var 0)) _ []
    intro z _ hx
    apply withGraphValue second (unaryTerms (.var 0)) _ []
    intro w _ hy
    exact recombineStep (extend hx) hy (extend (extend last))
  have d := graphInduction (T:=T) recombine (unaryTerms (.var 0)) (.var 0) 0 i
    (by rw [args]; exact reconstructZero) (by rw [args]; exact step)
  rw [args] at d
  exact weaken d (by simp)

private theorem pairDiagonalImpossible {a b c d u v : Term} {goal : L2.Form}
    (p : D T Γ (graph triangle (unaryTerms (.add a b)) u))
    (q : D T Γ (graph triangle (unaryTerms (.add c d)) v))
    (e : D T Γ (.eq (.add u b) (.add v d)))
    (h : D T Γ (.lt (.add a b) (.add c d))) : D T Γ goal := by
  let x := Term.add a b
  let y := Term.add c d
  let H := under T Γ
  have bound : D T Γ (.neg (.lt y (.succ x))) := by
    have bad : D T Γ (.imp (.lt y (.succ x)) (.lt y y)) := by
      refine H.imp_syl (H.iff_mp (lift (.ax (.ltSucc y x)))) (H.or_elim ?_ ?_)
      · exact introImp (ltTrans last (extend h))
      · exact introImp (mp (ltRwLeft y (eqSymm last)) (extend h))
    exact H.mp (H.contrapos bad) (selfBound y)
  have ne := triMonotone (triSucc p) q bound
  have z : D T Γ (.eq (.add (.add u b) a) (.add u x)) :=
    eqTrans (lift (addAssoc u b a)) (congrAddRight u (lift (addComm b a)))
  have lt : D T Γ (.lt (.add v d) (.succ (.add u x))) :=
    mp (ltRwLeft _ e) (mp (ltRwRight _ (congrSucc z)) (lift (ltAddSucc (.add u b) a)))
  exact H.mp (H.mp (H.ex_falso _ _) ne) (ltAddElimLeft lt)

/-- Equality of two Cantor codes forces equality of the diagonals and
then of both coordinates, by object arithmetic alone. -/
theorem pairUnique {a b c d u v : Term}
    (p : D T Γ (graph triangle (unaryTerms (.add a b)) u))
    (q : D T Γ (graph triangle (unaryTerms (.add c d)) v))
    (e : D T Γ (.eq (.add u b) (.add v d))) : D T Γ (.eq a c) ∧ D T Γ (.eq b d) := by
  let x := Term.add a b
  let y := Term.add c d
  let H := under T Γ
  have same : D T Γ (.eq x y) := by
    refine H.mp (H.or_elim (H.imp_id _) (H.or_elim ?_ ?_)) (lift (compareTotal x y))
    · exact introImp (pairDiagonalImpossible (extend p) (extend q) (extend e) last)
    · exact introImp (pairDiagonalImpossible (extend q) (extend p) (extend (eqSymm e)) last)
  have uv := compileFunctional triangle _ (unaryTerms y) u v (replaceArg same p) q
  have bd := addCancelLeft (eqTrans (congrAddLeft b (eqSymm uv)) e)
  exact ⟨mp (lift (addCancelRight a c d)) (eqTrans (congrAddRight a (eqSymm bd)) same),bd⟩

/-- Eliminate a pair graph into its two actual projections. -/
theorem decodePair {m : Nat} {p q : PR m} {ts : Fin m → Term}
    (h : D T Γ (graph (pair p q) ts i))
    (ha : D T Γ (graph p ts a)) (hb : D T Γ (graph q ts b)) :
    D T Γ (graph first (unaryTerms i) a) ∧ D T Γ (graph second (unaryTerms i) b) := by
  have both : D T Γ (.and (graph first (unaryTerms i) a) (graph second (unaryTerms i) b)) := by
    apply withGraphValue triangle (unaryTerms (.add a b)) _ []
    intro u _ hu
    have e := compileFunctional (pair p q) _ _ _ _
      (pairGraph (extend ha) (extend hb) hu) (extend h)
    apply withGraphValue first (unaryTerms i) _ []
    intro l _ hl
    apply withGraphValue second (unaryTerms i) _ []
    intro r _ hr
    apply withGraphValue triangle (unaryTerms (.add (.var l) (.var r))) _ []
    intro v _ hv
    have f := compileFunctional recombine _ _ _ _
      (reconstruct (extend (extend hl)) (extend hr) hv) (pairFirstSecond i)
    obtain ⟨left,right⟩ := pairUnique hv (extend (extend (extend hu)))
      (eqTrans f (eqSymm (extend (extend (extend e)))))
    exact (under T _).and_intro (graphEqOutput first _ left (extend (extend hl)))
      (graphEqOutput second _ right (extend hr))
  exact ⟨mp ((under T Γ).and_left _ _) both, mp ((under T Γ).and_right _ _) both⟩

/-- The projection graphs reconstruct the unique input code. -/
theorem encodePair {m : Nat} {p q : PR m} {ts : Fin m → Term}
    (ha : D T Γ (graph p ts a)) (hb : D T Γ (graph q ts b))
    (hx : D T Γ (graph first (unaryTerms i) a)) (hy : D T Γ (graph second (unaryTerms i) b)) :
    D T Γ (graph (pair p q) ts i) := by
  apply withGraphValue triangle (unaryTerms (.add a b)) _ []
  intro u _ hu
  have e := compileFunctional recombine _ _ _ _
    (reconstruct (extend hx) (extend hy) hu) (pairFirstSecond i)
  exact graphEqOutput (pair p q) ts e (pairGraph (extend ha) (extend hb) hu)

theorem second_lt_succ (hy : D T Γ (graph second (unaryTerms i) y)) :
    D T Γ (.lt y (.succ i)) := by
  apply withGraphValue first (unaryTerms i) _ []
  intro l _ hl
  apply withGraphValue triangle (unaryTerms (.add (.var l) y)) _ []
  intro v _ hv
  have f := compileFunctional recombine _ _ _ _
    (reconstruct (extend hl) (extend (extend hy)) hv) (pairFirstSecond i)
  exact mp (ltRwRight y (congrSucc (eqTrans (lift (addComm y (.var v))) f)))
    (lift (ltAddSucc y (.var v)))

/-- A PR-sized list with a nonempty code has a strictly smaller tail.
No canonicality premise is needed. -/
theorem tl_lt {m : Nat} {p : PR m} {ts : Fin m → Term}
    (h : D T Γ (graph p ts (.succ i))) (ht : D T Γ (graph (tl p) ts y)) :
    D T Γ (.lt y (.succ i)) := by
  have e := oneGraph h (predGraphSucc i)
  have r := (graphCompValues second (fun _ => one pred p) ts (unaryTerms i) y
    (fun j => Fin.cases e (fun k => Fin.elim0 k) j)).mp ht
  exact second_lt_succ r

/-- The coding relation on two input terms can be used in either
direction in the presence of arbitrary additional assumptions. -/
theorem pairRead (x y i : Term) :
    D T Γ (graph (pair (.proj 0) (.proj 1)) (pairTerms x y) i) ↔
    D T Γ (graph first (unaryTerms i) x) ∧ D T Γ (graph second (unaryTerms i) y) :=
  ⟨fun h => decodePair h (here x y) (there x y),
    fun h => encodePair (here x y) (there x y) h.1 h.2⟩

theorem pairLaw (x y i : Term) :
    D T Γ (.iff (graph (pair (.proj 0) (.proj 1)) (pairTerms x y) i)
      (.and (graph first (unaryTerms i) x) (graph second (unaryTerms i) y))) := by
  apply iffIntro
  · apply introImp
    obtain ⟨a,b⟩ := (pairRead (T:=T) (Γ:=Γ ++ [_]) x y i).mp last
    exact (under T _).and_intro a b
  · apply introImp
    let P := graph first (unaryTerms i) x
    let Q := graph second (unaryTerms i) y
    let H := under T (Γ ++ [.and P Q])
    exact (pairRead x y i).mpr ⟨H.mp (H.and_left P Q) last, H.mp (H.and_right P Q) last⟩

end Aperture.Graded.Port.Numerical.ProgramLaws

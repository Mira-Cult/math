import GradedClockArithmetic.ClosedOpening.ProgramLaws

/-!
# Triangular numbers and diagonal pairing in object arithmetic

Search terms · Cantor pairing | triangle recursion | strict increase |
monotonicity | PR graph induction | successor step

The argument works on arbitrary terms, including free variables. For the
monotonicity induction, the graph of the truncated difference of two
function values at output zero serves as a literal arithmetic formula.
-/
set_option autoImplicit false

namespace Aperture.Graded.Port.Numerical.ProgramLaws
open Aperture.Bridge Aperture.Code
open L2Logic L2Logic.ACA0.Context L2Logic.ACA0.PRWellFoundedness
open PALogic.Spec.PA (Term)
open PALogic.PRRepresentation PALogic.PAControls

variable {T : L2.Form → Prop} {Γ : List L2.Form} {m : Nat}

private theorem extendCtx {p : L2.Form} {Δ : List L2.Form} (h : D T Γ p) :
    D T (Γ ++ Δ) p := weaken h (fun _ hf => List.mem_append_left _ hf)

private theorem recent {p : L2.Form} : D T (Γ ++ [p]) p :=
  hyp (List.mem_append_right _ (List.mem_singleton_self _))

section Values
variable {x y : PR m} {ts : Fin m → Term} {a b c : Term} {f : PR 1}

theorem oneGraph (hx : D T Γ (graph x ts a))
    (hf : D T Γ (graph f (Fin.cases a Fin.elim0) c)) :
    D T Γ (graph (one f x) ts c) :=
  graphCompIntro f (fun _ => x) ts (Fin.cases (motive:=fun _ => Term) a Fin.elim0) c
    (fun i => Fin.cases hx (fun j => Fin.elim0 j) i) hf

theorem addGraph (hx : D T Γ (graph x ts a)) (hy : D T Γ (graph y ts b)) :
    D T Γ (graph (add x y) ts (.add a b)) :=
  mp ((under T Γ).iff_mpr (twoLaw plus (.add a b) hy hx))
    ((graphPlusEquiv a b _).mpr (eqRefl _))

theorem triZero : D T Γ (graph triangle (Fin.cases .zero Fin.elim0) .zero) :=
  graphRecZeroIntro .zero (inc (add (.proj 0) (.proj 1))) Fin.elim0 .zero (eqRefl _)

theorem triSucc {x : Term} (h : D T Γ (graph triangle (Fin.cases x Fin.elim0) a)) :
    D T Γ (graph triangle (Fin.cases (.succ x) Fin.elim0) (.succ (.add a x))) := by
  apply graphRecSuccIntro .zero (inc (add (.proj 0) (.proj 1))) Fin.elim0 x a _ h
  have u : D T Γ (graph (.proj 0) (pairTerms a x) a) := eqRefl a
  have v : D T Γ (graph (.proj 1) (pairTerms a x) x) := eqRefl x
  exact incValue (addGraph u v)

theorem pairGraph (hx : D T Γ (graph x ts a)) (hy : D T Γ (graph y ts b))
    (ht : D T Γ (graph triangle (Fin.cases (.add a b) Fin.elim0) c)) :
    D T Γ (graph (pair x y) ts (.add c b)) :=
  addGraph (oneGraph (addGraph hx hy) ht) hy

theorem pairGraphIff (out : Term) (hx : D T Γ (graph x ts a)) (hy : D T Γ (graph y ts b))
    (ht : D T Γ (graph triangle (Fin.cases (.add a b) Fin.elim0) c)) :
    D T Γ (.iff (graph (pair x y) ts out) (.eq (.add c b) out)) := by
  have h := pairGraph hx hy ht
  exact iffIntro (introImp (compileFunctional (pair x y) _ ts _ _ (extendCtx h) recent))
    (introImp (graphEqOutput (pair x y) ts recent (extendCtx h)))
end Values

/-- A local successor law in every arithmetic context. -/
def GrowsAtSucc (T : L2.Form → Prop) (p : PR 1) : Prop :=
  ∀ {Δ : List L2.Form} {x a b : Term},
    D T Δ (graph p (Fin.cases x Fin.elim0) a) →
    D T Δ (graph p (Fin.cases (.succ x) Fin.elim0) b) →
    D T Δ (.lt a b)

theorem triGrows : GrowsAtSucc T triangle := by
  intro Δ x a b hx hy
  have e := compileFunctional triangle Δ (Fin.cases (motive:=fun _ => Term) (.succ x) Fin.elim0)
    _ _ (triSucc hx) hy
  exact mp (ltRwRight a e) (lift (ltAddSucc a x))

private def gap (p : PR 1) : PR 2 := sub (one p (.proj 0)) (one p (.proj 1))

section Comparison
variable {p : PR 1} {x y a b : Term}

private theorem gapLaw
    (hx : D T Γ (graph p (Fin.cases x Fin.elim0) a))
    (hy : D T Γ (graph p (Fin.cases y Fin.elim0) b)) :
    D T Γ (.iff (graph (gap p) (pairTerms x y) .zero) (.neg (.lt b a))) := by
  have u : D T Γ (graph (.proj 0) (pairTerms x y) x) := eqRefl x
  have v : D T Γ (graph (.proj 1) (pairTerms x y) y) := eqRefl y
  exact subLaw (oneGraph u hx) (oneGraph v hy)

private theorem gapRight (e : D T Γ (.eq y b))
    (h : D T Γ (graph (gap p) (pairTerms x y) .zero)) :
    D T Γ (graph (gap p) (pairTerms x b) .zero) :=
  graphEqArgs (gap p) (pairTerms x y) (pairTerms x b) .zero (fun i =>
    Fin.cases (eqRefl x) (fun j => Fin.cases e (fun k => Fin.elim0 k) j) i) h

private theorem gapRefl (p : PR 1) (x : Term) :
    D T Γ (graph (gap p) (pairTerms x x) .zero) := by
  apply withGraphValue p (Fin.cases (motive:=fun _ => Term) x Fin.elim0) _ []
  intro a _ ha
  exact mp ((under T _).iff_mpr (gapLaw ha ha)) (notLtSelf _)

private theorem gapNext (step : GrowsAtSucc T p)
    (h : D T Γ (graph (gap p) (pairTerms x y) .zero)) :
    D T Γ (graph (gap p) (pairTerms x (.succ y)) .zero) := by
  apply withGraphValue p (Fin.cases (motive:=fun _ => Term) x Fin.elim0) _ []
  intro a _ ha
  apply withGraphValue p (Fin.cases (motive:=fun _ => Term) y Fin.elim0) _ []
  intro b _ hb
  apply withGraphValue p (Fin.cases (motive:=fun _ => Term) (.succ y) Fin.elim0) _ []
  intro c _ hc
  have prev := mp ((under T _).iff_mp (gapLaw (extendCtx ha) hb)) (extendCtx (extendCtx h))
  have up := step (extendCtx hb) hc
  apply mp ((under T _).iff_mpr (gapLaw (extendCtx (extendCtx ha)) hc))
  exact mp ((under T _).contrapos (introImp (ltTrans (extendCtx up) recent))) (extendCtx prev)

/-- Induct on the distance `d` with program `gap p`, keeping `x` fixed. -/
private theorem gapAdd (step : GrowsAtSucc T p) (x d : Term) :
    D T Γ (graph (gap p) (pairTerms x (.add x d)) .zero) := by
  let v := freshVar x.vars
  have vf : v ∉ x.vars := freshVar_not_mem x.vars
  let ts := pairTerms x (.add x (.var v))
  have subArgs (u : Term) :
      (fun i => (ts i).subst v u) = pairTerms x (.add x u) := by
    funext i
    refine Fin.cases ?_ (fun j => Fin.cases ?_ (fun k => Fin.elim0 k) j) i
    · exact term_subst_of_not_mem x v u vf
    · change (Term.add x (.var v)).subst v u = .add x u
      simp [Term.subst, term_subst_of_not_mem x v u vf]
  have base : D T [] (graph (gap p) (fun i => (ts i).subst v .zero) .zero) := by
    rw [subArgs]
    exact gapRight (eqSymm (lift (.ax (.pa3 x)))) (gapRefl p x)
  have next : D T [] (.imp (graph (gap p) ts .zero)
      (graph (gap p) (fun i => (ts i).subst v (.succ (.var v))) .zero)) := by
    rw [subArgs]
    apply introImp
    exact gapRight (eqSymm (lift (.ax (.pa4 x (.var v))))) (gapNext step recent)
  have h := graphInduction (gap p) ts .zero v d base next
  rw [subArgs] at h
  exact weaken h (by simp)

/-- A derivable strict successor law suffices for global monotonicity on
the whole arithmetic domain. The comparison uses `¬ y < x` for `x ≤ y`. -/
theorem GrowsAtSucc.monotone (step : GrowsAtSucc T p)
    (hx : D T Γ (graph p (Fin.cases x Fin.elim0) a))
    (hy : D T Γ (graph p (Fin.cases y Fin.elim0) b))
    (h : D T Γ (.neg (.lt y x))) : D T Γ (.neg (.lt b a)) := by
  let H := under T Γ
  apply mp (H.iff_mp (gapLaw hx hy))
  refine H.mp (H.or_elim ?_ (H.or_elim ?_ (H.mp (H.ex_falso _ _) h))) (lift (compareTotal x y))
  · exact introImp (gapRight recent (gapRefl p x))
  · apply introImp
    apply withDifference (t:=x) (u:=y) recent
    intro d
    exact gapRight (eqSymm recent) (gapAdd step x (.succ (.var d)))

theorem triMonotone (hx : D T Γ (graph triangle (Fin.cases x Fin.elim0) a))
    (hy : D T Γ (graph triangle (Fin.cases y Fin.elim0) b))
    (h : D T Γ (.neg (.lt y x))) : D T Γ (.neg (.lt b a)) :=
  triGrows.monotone hx hy h

end Comparison

#print axioms triMonotone
#print axioms pairGraphIff

end Aperture.Graded.Port.Numerical.ProgramLaws

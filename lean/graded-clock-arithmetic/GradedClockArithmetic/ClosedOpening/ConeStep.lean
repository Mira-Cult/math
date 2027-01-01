import GradedClockArithmetic.ClosedOpening.Saturation
import GradedClockArithmetic.ClosedOpening.ConeForm

/-!
# Prefix recognition and the next digit in object arithmetic

Search terms · occupied cones | first residual digit | prefix shift |
common-head iteration | extension | arithmetic graphs

Both tests inspect the same pair of residues after skipping the common
head. The first component decides prefixhood. The second component has a
digit exactly when a nonempty suffix remains. All proofs use actual
arithmetic terms for the three inputs.
-/
set_option autoImplicit false
namespace Aperture.Graded.Port.Numerical.ConeStep
open Aperture.Bridge Aperture.Code
open L2Logic L2Logic.ACA0.Context L2Logic.ACA0.PRWellFoundedness LogicCommon.Hilbert
open PALogic.Spec.PA (Term)
open ProgramLaws WordStep

variable {T : L2.Form → Prop} {Γ : List L2.Form}
variable {s t r w x y u v a b i : Term}

abbrev prefixAt (w x : Term) := graph ConeForm.prefixPR (pairTerms w x) (.num 1)
abbrev digitAt (w x i : Term) :=
  ConeForm.nextDigit.compile (Fin.cases (motive:=fun _ => Term) x (pairTerms i w))

private theorem grow {p : L2.Form} {Δ : List L2.Form} (h : D T Γ p) :
    D T (Γ ++ Δ) p := weaken h fun _ e => List.mem_append_left _ e

private theorem matched {m : Nat} {p q : PR m} {ts : Fin m → Term}
    (hp : D T Γ (graph p ts y)) (hq : D T Γ (graph q ts x))
    (hs : D T Γ (paired y x s)) (hr : D T Γ (graph (iterate skip) (pairTerms y s) r)) :
    D T Γ (graph (two (iterate skip) p (pair p q)) ts r) := by
  let H := under T Γ
  have pairValue := H.mp (H.iff_mpr (Iteration.pairRead s hp hq)) hs
  exact H.mp (H.iff_mpr (twoLaw (iterate skip) r hp pairValue)) hr

private theorem rejectOne {m : Nat} {p : PR m} {ts : Fin m → Term}
    (h : D T Γ (graph p ts .zero)) : D T Γ (.neg (graph p ts (.num 1))) := by
  have e : D T Γ (.imp (graph p ts (.num 1)) (.eq (.num 1) .zero)) :=
    introImp (compileFunctional p _ ts _ _ (hyp (by simp)) (grow h))
  exact mp ((under T Γ).contrapos e) (lift (.ax (.pa1 .zero)))

private theorem prefixProbe (hs : D T Γ (paired y x s))
    (hr : D T Γ (graph (iterate skip) (pairTerms y s) r))
    (hf : D T Γ (graph first (unaryTerms r) w)) :
    D T Γ (graph (one first (two (iterate skip) (.proj 0) (pair (.proj 0) (.proj 1))))
      (pairTerms y x) w) :=
  oneGraph (matched (eqRefl y) (eqRefl x) hs hr) hf

private theorem prefixYes (hs : D T Γ (paired y x s))
    (hr : D T Γ (graph (iterate skip) (pairTerms y s) r))
    (hf : D T Γ (graph first (unaryTerms r) .zero)) : D T Γ (prefixAt y x) :=
  mp ((under T Γ).iff_mpr (chooseZeroBranch (inc .zero) .zero (.num 1) (prefixProbe hs hr hf)))
    (incValue (x:=.zero) (a:=.zero) (eqRefl _))

private theorem prefixNo (hs : D T Γ (paired y x s))
    (hr : D T Γ (graph (iterate skip) (pairTerms y s) r))
    (hf : D T Γ (graph first (unaryTerms r) (.succ w))) : D T Γ (.neg (prefixAt y x)) :=
  rejectOne (mp ((under T Γ).iff_mpr (chooseSuccBranch (inc .zero) .zero .zero
    (prefixProbe hs hr hf))) (eqRefl _))

private abbrev suffix : PR 3 := one second (two (iterate skip) (.proj 2) (pair (.proj 2) (.proj 0)))
private abbrev headIs : PR 3 := eqIf (hd suffix) (.proj 1) (inc .zero) .zero
private abbrev triple (x i y : Term) : Fin 3 → Term := Fin.cases x (pairTerms i y)

private theorem digitProbe (i : Term) (hs : D T Γ (paired y x s))
    (hr : D T Γ (graph (iterate skip) (pairTerms y s) r))
    (hf : D T Γ (graph second (unaryTerms r) w)) :
    D T Γ (graph suffix (triple x i y) w) :=
  oneGraph (matched (eqRefl y) (eqRefl x) hs hr) hf

private theorem digitNo (i : Term) (hs : D T Γ (paired y x s))
    (hr : D T Γ (graph (iterate skip) (pairTerms y s) r))
    (hf : D T Γ (graph second (unaryTerms r) .zero)) : D T Γ (.neg (digitAt y x i)) :=
  rejectOne (mp ((under T Γ).iff_mpr (chooseZeroBranch .zero headIs .zero
    (digitProbe i hs hr hf))) (eqRefl _))

private theorem digitEq (i : Term) (hs : D T Γ (paired y x s))
    (hr : D T Γ (graph (iterate skip) (pairTerms y s) r))
    (hf : D T Γ (graph second (unaryTerms r) (.succ w)))
    (h : D T Γ (graph first (unaryTerms w) a)) :
    D T Γ (.iff (digitAt y x i) (.eq a i)) := by
  have val := digitProbe i hs hr hf
  have digit : D T Γ (graph (.proj 1) (triple x i y) i) := eqRefl _
  exact iffTrans (chooseSuccBranch .zero headIs (.num 1) val)
    (eqLaw (oneGraph (oneGraph val (predGraphSucc w)) h) digit)

theorem prefixNil (x : Term) : D T Γ (prefixAt .zero x) := by
  apply withGraphValue (pair (.proj 0) (.proj 1)) (pairTerms .zero x) _ []
  intro s _ hs
  exact prefixYes hs (Iteration.zero skip _) ((pairRead _ _ _).mp hs).1

theorem prefixEmpty (y : Term) : D T Γ (.neg (prefixAt (.succ y) .zero)) := by
  apply withGraphValue (pair (.proj 0) (.proj 1)) (pairTerms (.succ y) .zero) _ []
  intro s _ hs
  obtain ⟨hy,hx⟩ := (pairRead _ _ _).mp hs
  exact prefixNo hs (Iteration.frozen _ (Iteration.toConst (skipEmptyRight hy hx))) hy

theorem digitEmpty (i : Term) : D T Γ (.neg (digitAt .zero .zero i)) := by
  apply withGraphValue (pair (.proj 0) (.proj 1)) (pairTerms .zero .zero) _ []
  intro s _ hs
  exact digitNo i hs (Iteration.zero skip _) ((pairRead _ _ _).mp hs).2

theorem digitNonempty (i : Term) (h : D T Γ (graph first (unaryTerms x) a)) :
    D T Γ (.iff (digitAt .zero (.succ x) i) (.eq a i)) := by
  apply withGraphValue (pair (.proj 0) (.proj 1)) (pairTerms .zero (.succ x)) _ []
  intro s _ hs
  exact digitEq i hs (Iteration.zero skip _) ((pairRead _ _ _).mp hs).2 (grow h)

theorem prefixDifferent (ha : D T Γ (graph first (unaryTerms y) a))
    (hb : D T Γ (graph first (unaryTerms x) b)) (ne : D T Γ (.neg (.eq a b))) :
    D T Γ (.neg (prefixAt (.succ y) (.succ x))) := by
  apply withGraphValue (pair (.proj 0) (.proj 1)) (pairTerms (.succ y) (.succ x)) _ []
  intro s _ hs
  obtain ⟨hy,hx⟩ := (pairRead _ _ _).mp hs
  have h := skipDifferent hy hx (grow ha) (grow hb) (grow ne)
  exact prefixNo hs (Iteration.frozen _ (Iteration.toConst h)) hy

private theorem common {goal : L2.Form}
    (ha : D T Γ (graph first (unaryTerms y) a))
    (hb : D T Γ (graph first (unaryTerms x) b)) (eq : D T Γ (.eq a b))
    (hu : D T Γ (graph second (unaryTerms y) u)) (hv : D T Γ (graph second (unaryTerms x) v))
    (finish : ∀ Δ s t r, D T Δ (paired (.succ y) (.succ x) s) →
      D T Δ (graph (iterate skip) (pairTerms (.succ y) s) r) →
      D T Δ (paired u v t) → D T Δ (graph (iterate skip) (pairTerms u t) r) →
      D T Δ goal) : D T Γ goal := by
  apply withGraphValue (pair (.proj 0) (.proj 1)) (pairTerms (.succ y) (.succ x)) _ []
  intro s _ hs
  obtain ⟨hy,hx⟩ := (pairRead _ _ _).mp hs
  apply withGraphValue (pair (.proj 0) (.proj 1)) (pairTerms u v) _ []
  intro t _ ht
  have step := skipEqual (grow hy) (grow hx) (grow (grow ha)) (grow (grow hb))
    (grow (grow eq)) (grow (grow hu)) (grow (grow hv)) ht
  apply withGraphValue (iterate skip) (pairTerms u (.var t)) _ []
  intro r _ hr
  have fuel := Iteration.extraFuel Iteration.skipDrops (grow ((pairRead _ _ _).mp ht).1)
    hr (grow (grow (grow (second_lt_succ hu))))
  exact finish _ _ _ _ (grow (grow hs)) (mp ((under T _).iff_mpr
    (Iteration.loopStep y _ (Iteration.toConst (grow step)))) fuel) (grow ht) hr

theorem prefixEqual (ha : D T Γ (graph first (unaryTerms y) a))
    (hb : D T Γ (graph first (unaryTerms x) b)) (eq : D T Γ (.eq a b))
    (hu : D T Γ (graph second (unaryTerms y) u)) (hv : D T Γ (graph second (unaryTerms x) v)) :
    D T Γ (.iff (prefixAt (.succ y) (.succ x)) (prefixAt u v)) := by
  apply common ha hb eq hu hv
  intro Δ s t r hs hsr ht htr
  apply Iteration.coordinateCases first (unaryTerms r)
  · intro Ξ j hz
    have e := prefixYes (weaken hs j) (weaken hsr j) hz
    have f := prefixYes (weaken ht j) (weaken htr j) hz
    exact iffIntro (introImp (grow f)) (introImp (grow e))
  · intro Ξ j _ hp
    exact iffNegated (prefixNo (weaken hs j) (weaken hsr j) hp)
      (prefixNo (weaken ht j) (weaken htr j) hp)

theorem digitEqual (i : Term) (ha : D T Γ (graph first (unaryTerms y) a))
    (hb : D T Γ (graph first (unaryTerms x) b)) (eq : D T Γ (.eq a b))
    (hu : D T Γ (graph second (unaryTerms y) u)) (hv : D T Γ (graph second (unaryTerms x) v)) :
    D T Γ (.iff (digitAt (.succ y) (.succ x) i) (digitAt u v i)) := by
  apply common ha hb eq hu hv
  intro Δ s t r hs hsr ht htr
  apply Iteration.coordinateCases second (unaryTerms r)
  · intro Ξ j hz
    exact iffNegated (digitNo i (weaken hs j) (weaken hsr j) hz)
      (digitNo i (weaken ht j) (weaken htr j) hz)
  · intro Ξ j w hp
    apply withGraphValue first (unaryTerms w) _ []
    intro d _ hd
    have e := digitEq i (grow (weaken hs j)) (grow (weaken hsr j)) (grow hp) hd
    have f := digitEq i (grow (weaken ht j)) (grow (weaken htr j)) (grow hp) hd
    exact iffTrans e (iffIntro ((under T _).iff_mpr f) ((under T _).iff_mp f))

/-- Code 2 is [1], code 1 is [0]. The raw digit probe returns zero as
the next digit, even though the proposed prefix is absent. -/
theorem mismatchProbe :
    D T Γ (.and (digitAt (.num 2) (.num 1) .zero)
      (.neg (prefixAt (.num 2) (.num 1)))) := by
  have tri : D T Γ (graph triangle (unaryTerms (.num 1)) (.num 1)) :=
    graphEqOutput triangle _ (mp ((under T _).iff_mpr (succEqIff _ _)) (lift (.ax (.pa3 .zero))))
      (triSucc (x:=.zero) triZero)
  have a := firstReset firstZero secondZero (secondReset secondZero tri)
  have b : D T Γ (graph first (unaryTerms .zero) .zero) := firstZero
  have ne : D T Γ (.neg (.eq (.num 1) .zero)) := lift (.ax (.pa1 .zero))
  refine (under T Γ).and_intro ?_ (prefixDifferent a b ne)
  apply withGraphValue (pair (.proj 0) (.proj 1)) (pairTerms (.num 2) (.num 1)) _ []
  intro s _ hs
  obtain ⟨hy,hx⟩ := (pairRead _ _ _).mp hs
  have stop := skipDifferent hy hx (grow a) (grow b) (grow ne)
  have seen := digitEq .zero hs (Iteration.frozen _ (Iteration.toConst stop)) hx (grow b)
  exact mp ((under T _).iff_mpr seen) (eqRefl _)

end Aperture.Graded.Port.Numerical.ConeStep

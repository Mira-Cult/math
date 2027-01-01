import GradedClockArithmetic.ClosedOpening.Unpair
import GradedClockArithmetic.ClosedOpening.WordStep

/-!
# Saturation of the primitive recursive word comparator

Search terms · common head | Kleene–Brouwer | frozen loop | iteration
budget | nonstandard count | lexical recursion | object induction

The count used by compareWords is the first word's code. After stripping
one common head, the remaining count can be much larger than the tail.
The arithmetic induction here proves that all such excess steps are
stationary. The same induction applies to any unary program whose live
steps strictly decrease the first component of a pair.
-/
set_option autoImplicit false
namespace Aperture.Graded.Port.Numerical
open Aperture.Code Aperture.Bridge
open L2Logic L2Logic.Arithmetized L2Logic.ACA0.Context
open L2Logic.ACA0.PRWellFoundedness LogicCommon.Hilbert
open PALogic.Spec.PA (Term)
open ProgramLaws

variable {T : L2.Form → Prop} {Γ : List L2.Form}
variable {s t i y x u v a b : Term} {f : PR 1}

namespace Iteration

abbrev Included (Γ Δ : List L2.Form) := ∀ p ∈ Γ, p ∈ Δ
private theorem push {p : L2.Form} {Δ : List L2.Form} (h : D T Γ p) :
    D T (Γ ++ Δ) p := weaken h fun _ e => List.mem_append_left _ e
private theorem lastOne {p : L2.Form} : D T (Γ ++ [p]) p :=
  hyp (List.mem_append_right _ (List.mem_singleton_self _))
private theorem extendBy (Γ Δ : List L2.Form) : Included Γ (Γ ++ Δ) :=
  fun _ e => List.mem_append_left _ e
private theorem thenSub {Γ Δ Ξ : List L2.Form} (h : Included Γ Δ) (k : Included Δ Ξ) :
    Included Γ Ξ := fun p e => k p (h p e)

/-- Cases on a computed coordinate in the object theory. -/
theorem coordinateCases {goal : L2.Form} {m : Nat} (p : PR m) (ts : Fin m → Term)
    (zeroCase : ∀ Δ, Included Γ Δ → D T Δ (graph p ts .zero) → D T Δ goal)
    (succCase : ∀ Δ, Included Γ Δ → ∀ w, D T Δ (graph p ts (.succ w)) → D T Δ goal) :
    D T Γ goal := by
  apply withGraphValue p ts _ []
  intro z _ hz
  let Δ := Γ ++ [graph p ts (.var z)]
  let H := under T Δ
  refine H.mp (H.or_elim ?_ (H.or_elim ?_ (H.mp (H.ex_falso _ _)
    (lift (.ax (.ltZero (.var z))))))) (lift (compareZeroLeft (.var z)))
  · exact introImp (zeroCase _ (thenSub (extendBy _ _) (extendBy _ _))
      (graphEqOutput p ts (eqSymm lastOne) (push hz)))
  · apply introImp
    have l : D T (Δ ++ [.lt .zero (.var z)]) (.lt .zero (.var z)) := lastOne
    apply withDifference l
    intro d
    have e : D T (Δ ++ [.lt .zero (.var z)] ++ [.eq (.var z) (.add .zero (.succ (.var d)))])
        (.eq (.var z) (.succ (.var d))) :=
      eqTrans lastOne (liftPA (PALogic.PAControls.zero_add _))
    exact succCase _ (thenSub (extendBy _ _) (thenSub (extendBy _ _) (extendBy _ _)))
      _ (graphEqOutput p ts e (push (push hz)))

def Drops (T : L2.Form → Prop) (f : PR 1) : Prop :=
  ∀ {Γ : List L2.Form} {s y : Term} {goal : L2.Form},
    D T Γ (graph first (unaryTerms s) y) →
    (∀ Δ, Included Γ Δ → D T Δ (graph f (unaryTerms s) s) → D T Δ goal) →
    (∀ Δ, Included Γ Δ → ∀ t u, D T Δ (graph f (unaryTerms s) t) →
      D T Δ (graph first (unaryTerms t) u) → D T Δ (.lt u y) → D T Δ goal) →
    D T Γ goal

private abbrev boundTest : PR 2 := ltIf (one first (.proj 0)) (inc (.proj 1)) (inc .zero) .zero
private abbrev result (f : PR 1) : PR 2 := two (iterate f) (.proj 1) (.proj 0)
private abbrev stable (f : PR 1) : PR 2 := eqIf (one f (result f)) (result f) (inc .zero) .zero
private def statement (f : PR 1) : Relation 2 := .imp (.check boundTest) (.check (stable f))

private theorem boundRead (i : Term) (hy : D T Γ (graph first (unaryTerms s) y)) :
    D T Γ (.iff (graph boundTest (pairTerms s i) (.num 1)) (.lt y (.succ i))) := by
  have left : D T Γ (graph (.proj 0) (pairTerms s i) s) := eqRefl _
  have right : D T Γ (graph (.proj 1) (pairTerms s i) i) := eqRefl _
  exact ltLaw (oneGraph left hy) (incValue right)

private theorem stableRead (h : D T Γ (graph (iterate f) (pairTerms i s) t)) :
    D T Γ (.iff (graph (stable f) (pairTerms s i) (.num 1))
      (graph f (unaryTerms t) t)) := by
  have left : D T Γ (graph (.proj 0) (pairTerms s i) s) := eqRefl _
  have right : D T Γ (graph (.proj 1) (pairTerms s i) i) := eqRefl _
  have v := mp ((under T Γ).iff_mpr (twoLaw (iterate f) t right left)) h
  exact iffTrans (eqRead _ v) (oneRead f t v)

private theorem establish
    (proof : ∀ Δ, Included Γ Δ → ∀ y t, D T Δ (graph first (unaryTerms s) y) →
      D T Δ (graph (iterate f) (pairTerms i s) t) →
      D T Δ (.lt y (.succ i)) → D T Δ (graph f (unaryTerms t) t)) :
    D T Γ ((statement f).compile (pairTerms s i)) := by
  change D T Γ (.imp (graph boundTest (pairTerms s i) (.num 1))
    (graph (stable f) (pairTerms s i) (.num 1)))
  apply introImp
  apply withGraphValue first (unaryTerms s) _ []
  intro y _ hy
  apply withGraphValue (iterate f) (pairTerms i s) _ []
  intro t _ ht
  have l := mp ((under T _).iff_mp (boundRead i hy)) (push lastOne)
  exact mp ((under T _).iff_mpr (stableRead ht))
    (proof _ (thenSub (extendBy _ _) (thenSub (extendBy _ _) (extendBy _ _)))
      _ _ (push hy) ht (push l))

private theorem extract (d : D T Γ ((Relation.all (statement f)).compile (unaryTerms i)))
    (hy : D T Γ (graph first (unaryTerms s) y))
    (ht : D T Γ (graph (iterate f) (pairTerms i s) t))
    (l : D T Γ (.lt y (.succ i))) : D T Γ (graph f (unaryTerms t) t) := by
  let H := under T Γ
  have p : D T Γ (.imp (graph boundTest (pairTerms s i) (.num 1))
      (graph (stable f) (pairTerms s i) (.num 1))) :=
    Relation.allCompileElim (statement f) (unaryTerms i) s d
  exact H.mp (H.iff_mp (stableRead ht)) (H.mp p (H.mp (H.iff_mpr (boundRead i hy)) l))

private theorem less (h : D T Γ (.lt u y)) (l : D T Γ (.lt y (.succ i))) : D T Γ (.lt u i) := by
  let H := under T Γ
  exact H.mp (H.or_elim (introImp (ltTrans (push h) lastOne))
    (introImp (mp (ltRwRight u lastOne) (push h)))) (H.mp (H.iff_mp (lift (.ax (.ltSucc y i)))) l)

private theorem still (h : D T Γ (graph f (unaryTerms s) s))
    (ht : D T Γ (graph (iterate f) (pairTerms i s) t)) :
    D T Γ (graph f (unaryTerms t) t) := by
  have e := compileFunctional (iterate f) _ _ _ _ (frozen i (toConst h)) ht
  exact graphEqArgs f (unaryTerms s) (unaryTerms t) t
    (fun j => Fin.cases e (fun k => Fin.elim0 k) j) (graphEqOutput f _ e h)

theorem settled (drop : Drops T f) (hy : D T Γ (graph first (unaryTerms s) y))
    (ht : D T Γ (graph (iterate f) (pairTerms i s) t))
    (l : D T Γ (.lt y (.succ i))) : D T Γ (graph f (unaryTerms t) t) := by
  refine extract ?_ hy ht l
  apply Relation.allCompileElim (Relation.all (statement f)) Fin.elim0 i
  apply Relation.compileInduction
  · apply Relation.allCompileIntroFresh (statement f) (unaryTerms .zero) []
    intro z _ _ _
    apply establish
    intro Δ _ a b ha hb lt
    apply drop ha
    · exact fun _ j e => still e (weaken hb j)
    · intro Ξ j s' u' _ _ hu
      exact mp (mp ((under T Ξ).ex_falso _ _) (lift (.ax (.ltZero u'))))
        (less hu (weaken lt j))
  · intro k _ _
    apply Relation.allCompileIntroFresh (statement f) (unaryTerms (.succ (.var k))) []
    intro z _ _ _
    apply establish
    intro Δ h a b ha hb lt
    apply drop ha
    · exact fun _ j e => still e (weaken hb j)
    · intro Ξ j s' u' step rank hu
      have shorter := mp ((under T Ξ).iff_mp (loopStep (.var k) b (toConst step))) (weaken hb j)
      exact extract (weaken lastOne (thenSub h j)) rank shorter (less hu (weaken lt j))

/-- Extra fuel does not alter the result after the initial first-component
budget has been spent. -/
theorem extraFuel (drop : Drops T f) (hy : D T Γ (graph first (unaryTerms s) y))
    (ht : D T Γ (graph (iterate f) (pairTerms y s) t))
    (l : D T Γ (.lt y (.succ i))) : D T Γ (graph (iterate f) (pairTerms i s) t) := by
  have e := toConst (settled drop hy ht (ltSuccFromEq (eqRefl y)))
  let H := under T Γ
  refine H.mp (H.or_elim ?_ ?_) (H.mp (H.iff_mp (lift (.ax (.ltSucc y i)))) l)
  · exact introImp (frozenLater lastOne (push ht) (push e))
  · exact introImp (graphEqArgs (iterate f) (pairTerms y s) (pairTerms i s) t
      (fun j => Fin.cases lastOne (fun k => Fin.cases (eqRefl s) (fun r => Fin.elim0 r) k) j)
      (push ht))

theorem advanceSettled (g : PR 2) (hy : D T Γ (graph first (unaryTerms s) y))
    (ht : D T Γ (graph (iterate (advance g)) (pairTerms i s) t))
    (l : D T Γ (.lt y (.succ i))) : D T Γ (graph (advance g) (unaryTerms t) t) :=
  settled (advanceDrops g) hy ht l

private theorem equalDrop {goal : L2.Form}
    (hy : D T Γ (graph first (unaryTerms s) (.succ y)))
    (hx : D T Γ (graph second (unaryTerms s) (.succ x)))
    (ha : D T Γ (graph first (unaryTerms y) a))
    (hb : D T Γ (graph first (unaryTerms x) b))
    (eq : D T Γ (.eq a b))
    (drop : ∀ Δ, Included Γ Δ → ∀ t u, D T Δ (graph skip (unaryTerms s) t) →
      D T Δ (graph first (unaryTerms t) u) → D T Δ (.lt u (.succ y)) → D T Δ goal) :
    D T Γ goal := by
  apply withGraphValue second (unaryTerms y) _ []
  intro u _ hu
  apply withGraphValue second (unaryTerms x) _ []
  intro v _ hv
  apply withGraphValue (pair (.proj 0) (.proj 1)) (pairTerms (.var u) (.var v)) _ []
  intro t _ ht
  have left := ((ProgramLaws.pairRead _ _ _).mp ht).1
  refine drop _ (thenSub (extendBy _ _) (thenSub (extendBy _ _) (extendBy _ _))) _ _ ?_ left
    (push (push (second_lt_succ hu)))
  exact WordStep.skipEqual (push (push (push hy))) (push (push (push hx)))
    (push (push (push ha))) (push (push (push hb))) (push (push (push eq)))
    (push (push hu)) (push hv) ht

theorem skipDrops : Drops T skip := by
  intro Γ s y goal initial stop drop
  apply coordinateCases first (unaryTerms s)
  · exact fun _ j h => stop _ j (WordStep.skipEmptyLeft h)
  intro Δ j z hz
  apply coordinateCases second (unaryTerms s)
  · exact fun _ k h => stop _ (thenSub j k) (WordStep.skipEmptyRight (weaken hz k) h)
  intro Ξ k w hw
  have l := thenSub j k
  have he := compileFunctional first _ _ _ _ (weaken hz k) (weaken initial l)
  apply withGraphValue first (unaryTerms z) _ []
  intro a _ ha
  apply withGraphValue first (unaryTerms w) _ []
  intro b _ hb
  let P := L2.Form.eq (.var a) (.var b)
  let Θ := Ξ ++ [graph first (unaryTerms z) (.var a)] ++ [graph first (unaryTerms w) (.var b)]
  let H := under T Θ
  have sub : Included Ξ Θ := thenSub (extendBy _ _) (extendBy _ _)
  refine H.mp (H.or_elim (introImp ?_) (introImp ?_)) (H.imp_id (.neg P))
  · have inc : Included Ξ (Θ ++ [P]) := thenSub sub (extendBy _ _)
    apply equalDrop (weaken hz (thenSub k inc)) (weaken hw inc) (push (push ha)) (push hb) lastOne
    intro Ω m t u hstep hhead hlt
    exact drop _ (thenSub l (thenSub inc m)) _ _ hstep hhead
      (mp (ltRwRight _ (weaken he (thenSub inc m))) hlt)
  · have inc : Included Ξ (Θ ++ [.neg P]) := thenSub sub (extendBy _ _)
    exact stop _ (thenSub l inc) (WordStep.skipDifferent (weaken hz (thenSub k inc)) (weaken hw inc)
      (push (push ha)) (push hb) lastOne)

end Iteration

namespace WordStep

private theorem reverse {p q : L2.Form} (h : D T Γ (.iff p q)) : D T Γ (.iff q p) :=
  iffIntro ((under T Γ).iff_mpr h) ((under T Γ).iff_mp h)

theorem saturated (out : Term) (hs : D T Γ (paired y x s))
    (lt : D T Γ (.lt y (.succ i))) :
    D T Γ (.iff (graph run (pairTerms i s) out) (graph compareWords (pairTerms y x) out)) := by
  have hy := ((ProgramLaws.pairRead y x s).mp hs).1
  apply withGraphValue (iterate skip) (pairTerms y s) _ []
  intro t _ ht
  have hi := Iteration.extraFuel Iteration.skipDrops (Iteration.push hy) ht (Iteration.push lt)
  exact iffTrans (Iteration.oneRead finalTest out hi)
    (reverse (iffTrans (compareRun out (Iteration.push hs)) (Iteration.oneRead finalTest out ht)))

/-- Equal leading digits reduce comparison, at every output value, to
the original comparator on the tails, with its own exact fuel. -/
theorem equalHeads (out : Term) (ha : D T Γ (graph first (unaryTerms y) a))
    (hb : D T Γ (graph first (unaryTerms x) b)) (eq : D T Γ (.eq a b))
    (hu : D T Γ (graph second (unaryTerms y) u))
    (hv : D T Γ (graph second (unaryTerms x) v)) :
    D T Γ (.iff (graph compareWords (pairTerms (.succ y) (.succ x)) out)
      (graph compareWords (pairTerms u v) out)) := by
  apply withGraphValue (pair (.proj 0) (.proj 1)) (pairTerms u v) _ []
  intro t _ ht
  exact iffTrans (equalStep (Iteration.push ha) (Iteration.push hb) out (Iteration.push eq)
    (Iteration.push hu) (Iteration.push hv) ht)
    (saturated out ht (Iteration.push (second_lt_succ hu)))

end WordStep
end Aperture.Graded.Port.Numerical

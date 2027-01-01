import OrdinalAnalysisAdaptersACA0WOP436.UniformOmegaExponentGraph
set_option autoImplicit false
namespace L2Logic.OmegaExponent
open L2Logic.L2 L2Logic.Arithmetized L2Logic.Indexed L2Logic.CodedOmega
open PALogic.Spec.PA
open Aperture.Bridge
variable {U : Type} (M : U → Nat → Prop)
def graphBad (G : U) (D : Nat→Prop) (r : Nat→Nat→Prop) :=
  (∀ i, ∃ u, M G (pair i u)) ∧
  (∀ i u v, M G (pair i u) → M G (pair i v) → u=v) ∧
  (∀ i u, M G (pair i u) → D u) ∧
  (∀ i u v, M G (pair i u) → M G (pair (i+1) v) → r v u)
theorem badIndexed (a : Env) (s : IndexEnv U) (dom cmp : L2.Form)
    (D : Nat→Prop) (r : Nat→Nat→Prop)
    (hd : ∀ a, dom.holdsIndexed M a s ↔ D (a 1))
    (hr : ∀ a, cmp.holdsIndexed M a s ↔ r (a 2) (a 1)) :
    (badGraph dom cmp).holdsIndexed M a s ↔ graphBad M (s 0) D r := by
  classical
  simp only [badGraph,l2_and_holds,graphBad]
  have tg : totalGraph.holdsIndexed M a s ↔ ∀ i, ∃ u, M (s 0) (pair i u) := by
    unfold totalGraph
    change (∀ i, ¬∀ u, ¬(g 0 1).holdsIndexed M ((a.update 0 i).update 1 u) s) ↔ _
    simp only [Classical.not_forall_not,g,graphIndexed M _ _ 0 3 (.var 0) (.var 1) (by decide) (by decide)]
    rfl
  have sg : singleGraph.holdsIndexed M a s ↔ ∀ i u v,
      M (s 0) (pair i u) → M (s 0) (pair i v) → u=v := by
    unfold singleGraph
    change (∀ i u v, (g 0 1).holdsIndexed M (((a.update 0 i).update 1 u).update 2 v) s →
      (g 0 2).holdsIndexed M (((a.update 0 i).update 1 u).update 2 v) s → u=v) ↔ _
    simp only [g,graphIndexed M _ _ 0 3 (.var 0) (.var 1) (by decide) (by decide),
      graphIndexed M _ _ 0 3 (.var 0) (.var 2) (by decide) (by decide)]
    rfl
  have lg : (legalGraph dom).holdsIndexed M a s ↔ ∀ i u, M (s 0) (pair i u) → D u := by
    unfold legalGraph
    change (∀ i u, (g 0 1).holdsIndexed M ((a.update 0 i).update 1 u) s →
      dom.holdsIndexed M ((a.update 0 i).update 1 u) s) ↔ _
    simp only [g,graphIndexed M _ _ 0 3 (.var 0) (.var 1) (by decide) (by decide),hd]
    rfl
  have dg : (descendingGraph cmp).holdsIndexed M a s ↔ ∀ i u v,
      M (s 0) (pair i u) → M (s 0) (pair (i+1) v) → r v u := by
    unfold descendingGraph
    change (∀ i u v, (g 0 1).holdsIndexed M (((a.update 0 i).update 1 u).update 2 v) s →
      gNext.holdsIndexed M (((a.update 0 i).update 1 u).update 2 v) s →
      cmp.holdsIndexed M (((a.update 0 i).update 1 u).update 2 v) s) ↔ _
    simp only [g,gNext,graphIndexed M _ _ 0 3 (.var 0) (.var 1) (by decide) (by decide),
      graphIndexed M _ _ 0 3 (.succ (.var 0)) (.var 2) (by decide) (by decide),hr]
    rfl
  rw [tg,sg,lg,dg]
theorem inputWOIndexed (a : Env) (s : IndexEnv U) :
    (wellOrderFormula inDom inLess).holdsIndexed M a s ↔
      ∀ G : U, ¬ graphBad M G (M (s 1)) (fun x y => M (s 2) (pair x y)) := by
  change (∀ G : U, ¬ (badGraph inDom inLess).holdsIndexed M a (s.update 0 G)) ↔ _
  apply forall_congr' fun G => ?_
  rw [badIndexed M _ _ _ _ (M (s 1)) (fun x y => M (s 2) (pair x y))]
  · rfl
  · intro b
    exact inputDomainMeaning M b _
  · intro b
    exact inputComparisonMeaning M b _
theorem powerWOIndexed (a : Env) (s : IndexEnv U) :
    (wellOrderFormula powDom powLess).holdsIndexed M a s ↔
      ∀ G : U, ¬ graphBad M G (validMeaning M s) (lessMeaning M s) := by
  change (∀ G : U, ¬ (badGraph powDom powLess).holdsIndexed M a (s.update 0 G)) ↔ _
  apply forall_congr' fun G => ?_
  rw [badIndexed M _ _ _ _ (validMeaning M s) (lessMeaning M s)]
  · rfl
  · intro b
    exact domainMeaning M b _
  · intro b
    exact comparisonMeaning M b _

def strictLinear (s : IndexEnv U) : Prop :=
  (∀ a, M (s 1) a → ¬ M (s 2) (pair a a)) ∧
  (∀ a b c, M (s 1) a → M (s 1) b → M (s 1) c →
    M (s 2) (pair a b) → M (s 2) (pair b c) → M (s 2) (pair a c)) ∧
  (∀ a b, M (s 1) a → M (s 1) b → a=b ∨ M (s 2) (pair a b) ∨ M (s 2) (pair b a))
theorem linearMeaning (a : Env) (s : IndexEnv U) :
    linearF.holdsIndexed M a s ↔ strictLinear M s := by
  rw [linearF,Relation.compile_holds]
  simp only [linearOrder,strictLinear,andMeaning,Relation.holds,inDMeaning,lessXMeaning,orMeaning,eqMeaning,PR.eval,cons,Fin.cases_zero]
  rfl
theorem preservationMeaning (a : Env) (s : IndexEnv U) :
    preservationFormula.holdsIndexed M a s ↔
    ∀ D R : U, strictLinear M ((s.update 1 D).update 2 R) →
      (∀ G : U, ¬ graphBad M G (M D) (fun x y => M R (pair x y))) →
      ∀ G : U, ¬ graphBad M G (validMeaning M ((s.update 1 D).update 2 R))
        (lessMeaning M ((s.update 1 D).update 2 R)) := by
  change (∀ D R : U, linearF.holdsIndexed M a ((s.update 1 D).update 2 R) →
    (wellOrderFormula inDom inLess).holdsIndexed M a ((s.update 1 D).update 2 R) →
    (wellOrderFormula powDom powLess).holdsIndexed M a ((s.update 1 D).update 2 R)) ↔ _
  simp only [linearMeaning,inputWOIndexed,powerWOIndexed]
  rfl
#print axioms badIndexed
#print axioms preservationMeaning
end L2Logic.OmegaExponent

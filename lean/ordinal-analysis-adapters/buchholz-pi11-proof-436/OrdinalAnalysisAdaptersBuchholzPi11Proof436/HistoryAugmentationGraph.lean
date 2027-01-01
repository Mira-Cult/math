import OrdinalAnalysisAdaptersBuchholzPi11Proof436.HistorySelectorGraph
set_option autoImplicit false
namespace ParameterFreeReaders.Buchholz.ID.Candidates
open Aperture.Bridge Aperture.Code ParameterFreeReaders Numeric
open L2Logic.Arithmetized L2Logic.L2 L2Logic.ACA0.Context
variable {T : L2Form→Prop} {Γ : List L2Form}

theorem historyPredicateRead (history : PR 2) (p : PR 3) (ts : Fin 2→PATerm) (out : PATerm) :
    Deriv T Γ (graph (runtimePredicatePR history p 0 2) ts out) ↔ Deriv T Γ (graph history ts out) := by
  change Deriv T Γ (graph (two history (.proj 0) (.proj 1)) ts out) ↔ _
  have hvec : vec2 (ts 0) (ts 1)=ts := by
    funext i
    exact Fin.cases rfl (fun j=>Fin.cases rfl (fun k=>Fin.elim0 k) j) i
  have d:=graphCompValues (T:=T) (Γ:=Γ) history (Fin.cases (.proj 0) (fun _=>.proj 1)) ts
    (vec2 (ts 0) (ts 1)) out (fun i=>Fin.cases (eqRefl _) (fun _=>eqRefl _) i)
  rw [hvec] at d
  exact d

theorem topEdgeGraphRead (history : PR 2) (p : PR 3) (y x : PATerm) :
    FormEquiv T (litFormula history p (vec2 y x) topEdge) (graph history (vec2 y x) (.num 1)) := by
  have h : FormEquiv T (litFormula history p (vec2 y x) topEdge)
      (graph (runtimePredicatePR history p 0 2) (vec2 y x) (.num 1)) := by
    apply FormEquiv.ofDerives
    intro Γ
    exact arithAtomReadback (vec2 y x) history p 0 [.var 0,.var 1]
  exact h.trans (FormEquiv.ofDerives (fun _=>historyPredicateRead history p (vec2 y x) (.num 1)))

theorem historyPredSucc (a : PATerm) :
    Deriv T Γ (graph pred (fun _=>.succ a) a) := by
  apply withGraphValue pred (fun _=>a) _ []
  intro u _ h
  exact graphRecSuccIntro .zero (.proj 1) Fin.elim0 a (.var u) a h (eqRefl _)

theorem augmentedZeroLeft (p : PR 3) (t : ParameterFreeReaders.Term) (x out : PATerm) :
    Deriv T Γ (graph (augmentedHistoryPR p t) (vec2 .zero x) out) ↔ Deriv T Γ (.eq .zero out) := by
  unfold augmentedHistoryPR
  exact chooseZeroGraphZero _ _ _ _ _ (eqRefl _)

theorem augmentedSuccZero (p : PR 3) (t : ParameterFreeReaders.Term) (y : PATerm) :
    Deriv T Γ (graph (augmentedHistoryPR p t) (vec2 (.succ y) .zero) (.num 1)) := by
  unfold augmentedHistoryPR
  apply (chooseZeroGraphSucc _ _ _ _ y _ (eqRefl _)).mpr
  apply (chooseZeroGraphZero _ _ _ _ _ (eqRefl _)).mpr
  exact incGraph _ _ _ (eqRefl _)

theorem augmentedSuccSucc (p : PR 3) (t : ParameterFreeReaders.Term) (y x out : PATerm) :
    Deriv T Γ (graph (augmentedHistoryPR p t) (vec2 (.succ y) (.succ x)) out) ↔
    Deriv T Γ (graph (historyPR p t) (vec2 y x) out) := by
  unfold augmentedHistoryPR
  have a := chooseZeroGraphSucc (T:=T) (Γ:=Γ) (.proj (0:Fin 2)) .zero
    (chooseZero (.proj 1) (inc .zero) (two (historyPR p t) (one pred (.proj 0)) (one pred (.proj 1))))
    (vec2 (.succ y) (.succ x)) y out (eqRefl _)
  have b := chooseZeroGraphSucc (T:=T) (Γ:=Γ) (.proj (1:Fin 2)) (inc .zero)
    (two (historyPR p t) (one pred (.proj 0)) (one pred (.proj 1)))
    (vec2 (.succ y) (.succ x)) x out (eqRefl _)
  have g0 : Deriv T Γ (graph (one pred (.proj (0:Fin 2))) (vec2 (.succ y) (.succ x)) y) :=
    graphCompIntro pred (fun _=>.proj 0) _ (fun _=>.succ y) y (fun _=>eqRefl _) (historyPredSucc y)
  have g1 : Deriv T Γ (graph (one pred (.proj (1:Fin 2))) (vec2 (.succ y) (.succ x)) x) :=
    graphCompIntro pred (fun _=>.proj 1) _ (fun _=>.succ x) x (fun _=>eqRefl _) (historyPredSucc x)
  have c := graphCompValues (T:=T) (Γ:=Γ) (historyPR p t) (Fin.cases (one pred (.proj 0)) (fun _=>one pred (.proj 1)))
    (vec2 (.succ y) (.succ x)) (vec2 y x) out (fun i=>Fin.cases g0 (fun _=>g1) i)
  exact a.trans (b.trans c)

#print axioms topEdgeGraphRead
#print axioms augmentedZeroLeft
#print axioms augmentedSuccZero
#print axioms augmentedSuccSucc
end ParameterFreeReaders.Buchholz.ID.Candidates

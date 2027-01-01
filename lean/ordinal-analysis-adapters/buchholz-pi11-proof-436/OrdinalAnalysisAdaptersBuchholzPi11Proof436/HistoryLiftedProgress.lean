import OrdinalAnalysisAdaptersBuchholzPi11Proof436.HistoryLiftedSet
set_option autoImplicit false
namespace ParameterFreeReaders.Buchholz.ID.Candidates
open Aperture.Bridge ParameterFreeReaders Numeric
open L2Logic.Arithmetized L2Logic.L2 L2Logic.ACA0.Context LogicCommon.Hilbert
variable {T : L2Form→Prop} {Γ : List L2Form}

def predAt (history : PR 2) (p : PR 3) (X : Nat) (v : PATerm) : L2Form :=
  (edgePredRel history p topEdge X).compile (singletonTerm v)

def progressForm (history : PR 2) (p : PR 3) (X : Nat) : L2Form :=
  (edgeProgressRel history p topEdge X).compile Fin.elim0

theorem singletonCases (v : PATerm) : (Fin.cases v Fin.elim0 : Fin 1→PATerm)=singletonTerm v := by
  funext k
  exact Fin.cases rfl (fun j=>Fin.elim0 j) k

theorem predAtApply (history : PR 2) (p : PR 3) (X : Nat) (x y : PATerm)
    (h : Deriv T Γ (predAt history p X x))
    (e : Deriv T Γ (graph history (vec2 y x) (.num 1))) : Deriv T Γ (.mem y X) := by
  have inst := Relation.allCompileElim (.imp (nnfRelation history p topEdge 2) (.mem X (.proj 0)))
    (singletonTerm x) y h
  have ve : Fin.cases y (singletonTerm x)=vec2 y x := rfl
  rw [ve] at inst
  exact (projMemEquiv (vec2 y x) X 0).mp (mp inst ((topEdgeGraphRead history p y x).mpr e))

theorem progressApply (history : PR 2) (p : PR 3) (X : Nat) (x : PATerm)
    (h : Deriv T Γ (progressForm history p X))
    (e : Deriv T Γ (predAt history p X x)) : Deriv T Γ (.mem x X) := by
  have inst := Relation.allCompileElim (.imp (edgePredRel history p topEdge X) (.mem X (.proj 0))) Fin.elim0 x h
  rw [singletonCases] at inst
  exact (projMemEquiv (singletonTerm x) X 0).mp (mp inst e)

theorem predAtIntro (history : PR 2) (p : PR 3) (X : Nat) (x : PATerm)
    (branch : ∀ y : Nat, Deriv T (Γ++[graph history (vec2 (.var y) x) (.num 1)]) (.mem (.var y) X)) :
    Deriv T Γ (predAt history p X x) := by
  apply Relation.allCompileIntroFresh (.imp (nnfRelation history p topEdge 2) (.mem X (.proj 0))) (singletonTerm x) []
  intro y _ _ _
  apply introImp
  let E := litFormula history p (vec2 (.var y) x) topEdge
  let Δ:=Γ++[E]
  have e : Deriv T Δ E:=hyp (by simp [Δ])
  have g := (topEdgeGraphRead history p (.var y) x).mp e
  have mem : Deriv T Δ (.mem (.var y) X):=
    mp (weaken (introImp (branch y)) (fun _ hf=>List.mem_append_left _ hf)) g
  exact (projMemEquiv (vec2 (.var y) x) X 0).mpr mem

theorem liftedBase (p : PR 3) (t : ParameterFreeReaders.Term) (X S : Nat)
    (hY : ∀ v : PATerm,CtxEquiv T Γ (.mem v S) ((liftHistorySet X).compile (singletonTerm v)))
    (hPred : Deriv T Γ (predAt (augmentedHistoryPR p t) p S .zero)) :
    Deriv T Γ (.mem .zero S) := by
  have all : Deriv T Γ ((allInSet X).compile Fin.elim0) := by
    apply Relation.allCompileIntroFresh (.mem X (.proj 0)) Fin.elim0 []
    intro y _ _ _
    rw [singletonCases]
    have yMem:=predAtApply (augmentedHistoryPR p t) p S .zero (.succ (.var y)) hPred (augmentedSuccZero p t (.var y))
    exact (projMemEquiv (singletonTerm (.var y)) X 0).mpr ((liftSetSucc X (.var y)).mp ((hY _).mp yMem))
  exact (hY .zero).mpr ((liftSetZero X).mpr all)

theorem liftedSucc (p : PR 3) (t : ParameterFreeReaders.Term) (X S : Nat) (a : PATerm)
    (hY : ∀ v : PATerm,CtxEquiv T Γ (.mem v S) ((liftHistorySet X).compile (singletonTerm v)))
    (hOrig : Deriv T Γ (progressForm (historyPR p t) p X))
    (hPred : Deriv T Γ (predAt (augmentedHistoryPR p t) p S (.succ a))) :
    Deriv T Γ (.mem (.succ a) S) := by
  have predOrig : Deriv T Γ (predAt (historyPR p t) p X a) := by
    apply predAtIntro (historyPR p t) p X a
    intro y
    let Δ:=Γ++[graph (historyPR p t) (vec2 (.var y) a) (.num 1)]
    have ext : ∀ f∈Γ,f∈Δ:=fun _ hf=>List.mem_append_left _ hf
    have orig : Deriv T Δ (graph (historyPR p t) (vec2 (.var y) a) (.num 1)):=hyp (by simp [Δ])
    have aug := (augmentedSuccSucc (T:=T) (Γ:=Δ) p t (.var y) a (.num 1)).mpr orig
    have my := predAtApply (augmentedHistoryPR p t) p S (.succ a) (.succ (.var y)) (weaken hPred ext) aug
    exact (liftSetSucc X (.var y)).mp (((hY _).weakenTo ext).mp my)
  have my := progressApply (historyPR p t) p X a hOrig predOrig
  exact (hY (.succ a)).mpr ((liftSetSucc X a).mpr my)

theorem liftedProgress (p : PR 3) (t : ParameterFreeReaders.Term) (X S : Nat)
    (hY : ∀ v : PATerm,CtxEquiv T Γ (.mem v S) ((liftHistorySet X).compile (singletonTerm v)))
    (hOrig : Deriv T Γ (progressForm (historyPR p t) p X)) :
    Deriv T Γ (progressForm (augmentedHistoryPR p t) p S) := by
  let B:=Relation.imp (edgePredRel (augmentedHistoryPR p t) p topEdge S) (.mem S (.proj 0))
  have base : Deriv T Γ (B.compile (Fin.cases .zero Fin.elim0)) := by
    rw [singletonCases]
    apply introImp
    let P:=predAt (augmentedHistoryPR p t) p S .zero
    let Δ:=Γ++[P]
    have ext : ∀ f∈Γ,f∈Δ:=fun _ hf=>List.mem_append_left _ hf
    exact (projMemEquiv (singletonTerm .zero) S 0).mpr
      (liftedBase p t X S (fun v=>(hY v).weakenTo ext) (hyp (Γ:=Δ) (p:=P) (by simp [Δ])))
  apply Relation.compileInduction B Fin.elim0 base
  intro x _ _
  rw [singletonCases,singletonCases]
  apply introImp
  let P:=predAt (augmentedHistoryPR p t) p S (.succ (.var x))
  let Δ:=Γ++[B.compile (singletonTerm (.var x))]++[P]
  have ext : ∀ f∈Γ,f∈Δ:=fun _ hf=>List.mem_append_left _ (List.mem_append_left _ hf)
  exact (projMemEquiv (singletonTerm (.succ (.var x))) S 0).mpr
    (liftedSucc p t X S (.var x) (fun v=>(hY v).weakenTo ext) (weaken hOrig ext) (hyp (Γ:=Δ) (p:=P) (by simp [Δ])))

#print axioms liftedProgress
end ParameterFreeReaders.Buchholz.ID.Candidates

import OrdinalAnalysisAdaptersBuchholzPi11Proof436.HistoryAugmentationGraph
set_option autoImplicit false
namespace ParameterFreeReaders.Buchholz.ID.Candidates
open Aperture.Bridge Aperture.Code
open L2Logic.Arithmetized L2Logic.L2 L2Logic.ACA0.Context LogicCommon.Hilbert
variable {T : L2Form→Prop} {Γ : List L2Form}

def zeroFlagPR : PR 1 := chooseZero (.proj 0) (inc .zero) .zero
def allInSet (X : Nat) : Relation 0 := .all (.mem X (.proj 0))
def allInSetIgnore (X : Nat) : Relation 1 := .all (.mem X (.proj 0))

def liftHistorySet (X : Nat) : Relation 1 :=
  .and (.imp (.check zeroFlagPR) (allInSetIgnore X))
    (.imp (.neg (.check zeroFlagPR)) (.mem X pred))

theorem zeroFlagZero : Deriv T Γ ((Relation.check zeroFlagPR).compile (singletonTerm .zero)) := by
  apply (chooseZeroGraphZero _ _ _ _ _ (eqRefl _)).mpr
  exact incGraph _ _ _ (eqRefl _)

theorem zeroFlagSucc (a : PATerm) :
    Deriv T Γ (.neg ((Relation.check zeroFlagPR).compile (singletonTerm (.succ a)))) := by
  let P := (Relation.check zeroFlagPR).compile (singletonTerm (.succ a))
  have contra : Deriv T Γ (.imp P (.eq .zero (.num 1))) := by
    apply introImp
    exact (chooseZeroGraphSucc (T:=T) (Γ:=Γ++[P]) _ _ _ _ a _ (eqRefl _)).mp (hyp (p:=P) (by simp))
  have h : Deriv T Γ (.neg (.eq .zero (.num 1))) := by
    have d : Deriv T Γ (.neg (.eq (.num 1) .zero)):=lift (.ax (.pa1 .zero))
    have e : Deriv T Γ (.imp (.eq .zero (.num 1)) (.eq (.num 1) .zero)) := by
      apply introImp
      exact eqSymm (hyp (by simp))
    exact mp ((under T Γ).contrapos e) d
  exact mp ((under T Γ).contrapos contra) h

theorem allIgnoreEquiv (X : Nat) (v : PATerm) :
    FormEquiv T ((allInSetIgnore X).compile (singletonTerm v)) ((allInSet X).compile Fin.elim0) := by
  apply FormEquiv.allRel _ _ _ _
  intro a
  exact (projMemEquiv (Fin.cases a (singletonTerm v)) X 0).trans
    (projMemEquiv (Fin.cases a Fin.elim0) X 0).symm

theorem liftSetZero (X : Nat) :
    CtxEquiv T Γ ((liftHistorySet X).compile (singletonTerm .zero)) ((allInSet X).compile Fin.elim0) := by
  let Z:=(Relation.check zeroFlagPR).compile (singletonTerm .zero)
  let A:=(allInSetIgnore X).compile (singletonTerm .zero)
  let B:=(Relation.mem X pred).compile (singletonTerm .zero)
  change CtxEquiv T Γ (.and (.imp Z A) (.imp (.neg Z) B)) _
  constructor
  · apply introImp
    have d : Deriv T (Γ++[.and (.imp Z A) (.imp (.neg Z) B)]) (.and (.imp Z A) (.imp (.neg Z) B)):=hyp (by simp)
    exact (allIgnoreEquiv X .zero).mp (mp ((under T _).mp ((under T _).and_left _ _) d) zeroFlagZero)
  · apply introImp
    have all : Deriv T (Γ++[(allInSet X).compile Fin.elim0]) A:=
      (allIgnoreEquiv X .zero).mpr (hyp (by simp))
    apply (under T _).and_intro
    · apply introImp
      exact weaken all (fun _ hf=>List.mem_append_left _ hf)
    · apply introImp
      exact mp (mp ((under T _).ex_falso Z B) (hyp (p:=.neg Z) (by simp))) zeroFlagZero

theorem liftSetSucc (X : Nat) (a : PATerm) :
    CtxEquiv T Γ ((liftHistorySet X).compile (singletonTerm (.succ a))) (.mem a X) := by
  let Z:=(Relation.check zeroFlagPR).compile (singletonTerm (.succ a))
  let A:=(allInSetIgnore X).compile (singletonTerm (.succ a))
  let B:=(Relation.mem X pred).compile (singletonTerm (.succ a))
  change CtxEquiv T Γ (.and (.imp Z A) (.imp (.neg Z) B)) _
  constructor
  · apply introImp
    let Δ:=Γ++[.and (.imp Z A) (.imp (.neg Z) B)]
    have d : Deriv T Δ (.and (.imp Z A) (.imp (.neg Z) B)):=hyp (by simp [Δ])
    have b : Deriv T Δ B:=mp (mp ((under T Δ).and_right _ _) d) (zeroFlagSucc a)
    exact (Relation.memCompileValue pred (singletonTerm (.succ a)) X a (historyPredSucc a)).mp b
  · apply introImp
    let Δ:=Γ++[.mem a X]
    have b : Deriv T Δ B:=(Relation.memCompileValue pred (singletonTerm (.succ a)) X a (historyPredSucc a)).mpr (hyp (by simp [Δ]))
    apply (under T Δ).and_intro
    · apply introImp
      exact mp (mp ((under T _).ex_falso Z A) (zeroFlagSucc a)) (hyp (p:=Z) (by simp [Δ]))
    · apply introImp
      exact weaken b (fun _ hf=>List.mem_append_left _ hf)

#print axioms liftSetZero
#print axioms liftSetSucc
end ParameterFreeReaders.Buchholz.ID.Candidates

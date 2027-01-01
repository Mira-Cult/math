import OrdinalAnalysisAdaptersBuchholzPi11Proof436.HistoryLiftedProgress
set_option autoImplicit false
namespace ParameterFreeReaders.Buchholz.ID.Candidates
open Aperture.Bridge ParameterFreeReaders Numeric
open L2Logic.Arithmetized L2Logic.L2 L2Logic.ACA0.Context LogicCommon.Hilbert
open L2Logic.Pi11CA0.Accessibility
variable {T : L2Form→Prop} {Γ : List L2Form}

theorem topProgSetSubst (p : PR 3) (t : ParameterFreeReaders.Term) (S V : Nat) :
    (prog (topRowData p t) S).subst1 S V=prog (topRowData p t) V := by
  let d:=topRowData p t
  have he : d.L.subst1 S V=d.L :=
    arithSubstFreshSet d.L d.arithL S V (by
      simp [d,topRowData,runtimeRowData,edgeFormula,topEdge,nnfRelation,signRel,positiveRel,Relation.compile,L2Logic.ofPA_freeSetVars_nil])
  unfold prog pred mem my
  simp only [Form.subst1]
  rw [he]
  simp [d,topRowData,runtimeRowData,Form.subst0,Form.subst1]

theorem topProgressUse (p : PR 3) (t : ParameterFreeReaders.Term) (S V : Nat)
    (h : Deriv T Γ (topProgressFormula p t S))
    (hp : Deriv T Γ (progressForm (augmentedHistoryPR p t) p V)) :
    Deriv T Γ (.mem .zero V) := by
  have har : IsArith (.imp (prog (topRowData p t) S) (.mem .zero S)) := by
    unfold topRowData prog pred my mem runtimeRowData
    simp only [IsArith]
    exact ⟨⟨True.intro,⟨Relation.compile_arith _ _,True.intro,True.intro⟩,True.intro⟩,True.intro⟩
  have inst := all1Elim h V (arithSafeSet _ har S V)
  have e : (L2Logic.L2.Form.imp (prog (topRowData p t) S) (.mem .zero S)).subst1 S V =
      .imp (prog (topRowData p t) V) (.mem .zero V) := by
    simp [Form.subst1,topProgSetSubst]
  rw [e] at inst
  exact mp inst ((rowProgressEquiv (augmentedHistoryPR p t) p 0 topEdge (by trivial) V).mpr hp)

/-- Literal transfinite induction for the original padded history
comparator, with all natural-number codes and arbitrary subsets. -/
def originalHistoryWOFormula (p : PR 3) (t : ParameterFreeReaders.Term) : L2Form :=
  .all1 0 (.imp (progressForm (historyPR p t) p 0) ((allInSet 0).compile Fin.elim0))

theorem originalProgressSetScope (history : PR 2) (p : PR 3) (X S : Nat) (h : S≠X) :
    S∉(progressForm history p X).freeSetVars := by
  simp [progressForm,edgeProgressRel,edgePredRel,topEdge,nnfRelation,signRel,positiveRel,Relation.compile,
    Form.freeSetVars,Form.ex0,Form.and,L2Logic.ofPA_freeSetVars_nil,h]

theorem liftSetScope (X S : Nat) (h : S≠X) (v : PATerm) :
    S∉((liftHistorySet X).compile (singletonTerm v)).freeSetVars := by
  simp [liftHistorySet,allInSetIgnore,Relation.compile,Relation.and,Form.ex0,Form.and,Form.freeSetVars,L2Logic.ofPA_freeSetVars_nil,h]

theorem allMemberScope (X S : Nat) (h : S≠X) :
    S∉((allInSet X).compile Fin.elim0).freeSetVars := by
  simp [allInSet,Relation.compile,Form.ex0,Form.and,Form.freeSetVars,L2Logic.ofPA_freeSetVars_nil,h]

theorem originalHistoryWOOfTop (p : PR 3) (t : ParameterFreeReaders.Term) (S : Nat)
    (h : L2Logic.Pi11CA0.Derives (topProgressFormula p t S)) :
    L2Logic.Pi11CA0.Derives (originalHistoryWOFormula p t) := by
  change Deriv L2Logic.Pi11CA0.Extra [] (originalHistoryWOFormula p t)
  apply gen1
  · apply introImp
    let X := 0
    let V := 1
    let P:=progressForm (historyPR p t) p X
    let Γ:=[P]
    let F:=Relation.relationFiberSpec (liftHistorySet X) Fin.elim0 V 0
    have c : Deriv L2Logic.Pi11CA0.Extra Γ (.ex1 V F) := by
      apply Relation.relationFiberDerives
      rw [singletonCases]
      exact liftSetScope X V (by decide) _
    apply ex1Elim c
    · let Δ:=Γ++[F]
      have fib (v : PATerm) : CtxEquiv L2Logic.Pi11CA0.Extra Δ (.mem v V)
          ((liftHistorySet X).compile (singletonTerm v)) := by
        rw [←singletonCases]
        exact fiberAt _ _ V 0 (fun i=>Fin.elim0 i) (hyp (p:=F) (by simp [Δ])) v
      have orig : Deriv L2Logic.Pi11CA0.Extra Δ P:=hyp (by simp [Δ,Γ])
      have prog := liftedProgress p t X V fib orig
      have top := topProgressUse p t S V (lift h) prog
      exact (liftSetZero X).mp ((fib .zero).mp top)
    · intro f hf
      have e:f=P:=by simpa [Γ] using hf
      subst f
      exact originalProgressSetScope _ _ _ _ (by decide)
    · exact allMemberScope X V (by decide)
  · simp

theorem originalNamedHistoryWOOfAtomicRoster (p : PR 3)
    {D : List NamedTy} {t : ParameterFreeReaders.Term} {A : NamedTy}
    (bank : Acyclic D) (h : PositiveTyped D [] t A)
    (atoms : ∀ q∈(virtualNamedHistory p bank h).atomicRoster,
      RelativeSequent L2Logic.Pi11CA0.Extra (augmentedHistoryPR p t) p
        ((compressedRowData bank p t).map rowSpec) q) :
    L2Logic.Pi11CA0.Derives (originalHistoryWOFormula p t) :=
  originalHistoryWOOfTop p t (1+D.length) (compressedTopProgress p bank h atoms)

theorem originalTypedHistoryWOOfAtomicRoster (p : PR 3)
    {t : ParameterFreeReaders.Term} {A : Ty} (h : Typed [] t A)
    (atoms : ∀ q∈(h.compressedAnalyticSource p).atomicRoster,
      RelativeSequent L2Logic.Pi11CA0.Extra (augmentedHistoryPR p t) p
        ((compressedRowData h.analyticCompilation.acyclic p t).map rowSpec) q) :
    L2Logic.Pi11CA0.Derives (originalHistoryWOFormula p t) :=
  originalNamedHistoryWOOfAtomicRoster p h.analyticCompilation.acyclic h.analyticCompilation.positive atoms

#print axioms originalHistoryWOOfTop
#print axioms originalTypedHistoryWOOfAtomicRoster
end ParameterFreeReaders.Buchholz.ID.Candidates

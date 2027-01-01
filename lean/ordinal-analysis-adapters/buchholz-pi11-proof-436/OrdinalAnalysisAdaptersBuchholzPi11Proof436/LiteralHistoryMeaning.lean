import OrdinalAnalysisAdaptersBuchholzPi11Proof436.LiteralHistoryWO
set_option autoImplicit false
namespace ParameterFreeReaders.Buchholz.ID.Candidates
open Aperture.Bridge ParameterFreeReaders Numeric Aperture.KB
open L2Logic.Arithmetized L2Logic.L2 PALogic.Spec.PA

theorem edgeHolds {U : Type} (M : U→Nat→Prop) (s : IndexEnv U)
    (history : PR 2) (p : PR 3) (y x : Nat) :
    (nnfRelation history p topEdge 2).holds M s (cons y (cons x Fin.elim0)) ↔
      test history y x=1 := by
  rw [nnfRelationExact]
  change runtimeTruth history p 0 [y,x]=true ↔ _
  exact truthHistory _ _ _ _

theorem progressExact {U : Type} (M : U→Nat→Prop) (s : IndexEnv U)
    (history : PR 2) (p : PR 3) (X : Nat) (a : Env) :
    (progressForm history p X).holdsIndexed M a s ↔
      ∀ x, (∀ y,test history y x=1→M (s X) y) → M (s X) x := by
  rw [progressForm,Relation.compile_holds]
  change (∀ x, (∀ y,(nnfRelation history p topEdge 2).holds M s
      (cons y (cons x (fun i=>(i.elim0 : PATerm).eval a)))→M (s X) y)→M (s X) x) ↔ _
  have he : (fun i : Fin 0=>(i.elim0 : PATerm).eval a)=Fin.elim0:=funext (fun i=>Fin.elim0 i)
  rw [he]
  simp only [edgeHolds]

theorem allInSetExact {U : Type} (M : U→Nat→Prop) (s : IndexEnv U)
    (X : Nat) (a : Env) :
    ((allInSet X).compile Fin.elim0).holdsIndexed M a s ↔ ∀ x,M (s X) x := by
  rw [Relation.compile_holds]
  rfl

/-- The independent full-standard meaning of the actual object formula
is well-foundedness of the original padded history comparator, not
the augmented presentation or the conventional bound. -/
theorem originalHistoryWOFullMeaning (p : PR 3) (t : ParameterFreeReaders.Term)
    (a : Env) (s : IndexEnv (Nat→Prop)) :
    (originalHistoryWOFormula p t).holdsIndexed (fun S : Nat→Prop=>S) a s ↔
    WellFounded (fun y x=>test (historyPR p t) y x=1) := by
  change (∀ S : Nat→Prop,(progressForm (historyPR p t) p 0).holdsIndexed (fun S : Nat→Prop=>S) a (s.update 0 S) →
    ((allInSet 0).compile Fin.elim0).holdsIndexed (fun S : Nat→Prop=>S) a (s.update 0 S)) ↔ _
  simp only [progressExact,allInSetExact,IndexEnv.update,ite_true]
  constructor
  · intro h
    exact ⟨h (fun x=>Acc (fun y x=>test (historyPR p t) y x=1) x) (fun x hx=>Acc.intro x hx)⟩
  · intro h X hp x
    exact h.induction x hp

theorem originalHistoryCompareFullMeaning (p : PR 3) (t : ParameterFreeReaders.Term)
    (a : Env) (s : IndexEnv (Nat→Prop)) :
    (originalHistoryWOFormula p t).holdsIndexed (fun S : Nat→Prop=>S) a s ↔
    WellFounded (fun y x=>compare (dispatch p) t y x=true) := by
  rw [originalHistoryWOFullMeaning]
  constructor
  · intro h; exact Subrelation.wf (fun {_ _} he=>(historyPRExact p t _ _).mpr he) h
  · intro h; exact Subrelation.wf (fun {_ _} he=>(historyPRExact p t _ _).mp he) h

#print axioms originalHistoryWOFullMeaning
#print axioms originalHistoryCompareFullMeaning
end ParameterFreeReaders.Buchholz.ID.Candidates

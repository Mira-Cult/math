import OrdinalAnalysisAdaptersGroundReader436.RestrictedRowMap
/-! Exact original existential row after substituting a second decoded tuple. -/
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 6000
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
namespace L2Logic.RCA0.Least.TupleRows
open L2Logic.L2 L2Logic.RCA0.Context LogicCommon.Hilbert
open L2Logic.CodedOmega (pairFormula)
open L2Logic.RCA0.Least (project)
open L2Logic.ACA0.Context (boundNums boundNums_subst substNumFresh safeVarOfNoBind safeNumSuccSelf)
open PALogic.Spec.PA (Term)
def recordAt (i code z : Term) := Form.and (pairFormula i code z) (.mem z 0)
def mixRecord (n c a : Nat) (i code z : Term) :=
  Form.and (recordAt i code z) (mixed n c a code)
theorem mixRecordSubst (n c a : Nat) (i code z t : Term) (x : Nat)
    (hx : x<20) :
    (mixRecord n c a i code z).subst0 x t =
      mixRecord n c a (i.subst x t) (code.subst x t) (z.subst x t) := by
  simp [mixRecord,recordAt,Form.and,Form.subst0,pairFormula,Term.subst,mixedSubst _ _ _ _ _ _ hx]
theorem mixRecordNoBind (n c a : Nat) (i code z : Term) : boundNums (mixRecord n c a i code z)=[] := by
  simp [mixRecord,recordAt,Form.and,boundNums,pairFormula,mixedNoBind]
theorem auxRosterGoodMixed (n j k : Nat) (h : j+n<k) (i z : Term) :
    RosterGood (auxRoster n j k) (mixRecord n k j i (v 2) z) := by
  constructor
  · rw [auxOld]; exact auxNodup _ _
  · exact auxDisjoint _ _ _ h
  · simp [mixRecordNoBind]
  · simp [mixRecordNoBind]
theorem lowAux (n j x : Nat) (hx : x<20) : x∉auxs n j := by
  intro h; obtain ⟨i,_,e⟩:=auxsMem.mp h; simp [aux] at e; omega
private theorem mixAtCode (n j k : Nat) :
    (Form.ex0 0 (Form.ex0 3 (project (auxs n j)
      (mixRecord n k j (v 0) (v 8) (v 3))))).subst0 8 (v 2) =
    .ex0 0 (.ex0 3 (project (auxs n j) (mixRecord n k j (v 0) (v 2) (v 3)))) := by
  simp only [Form.ex0,Form.subst0,show 0≠8 by decide,show 3≠8 by decide,ite_false]
  rw [projectSubst _ _ _ _ (lowAux _ _ _ (by decide)),
      mixRecordSubst _ _ _ _ _ _ _ _ (by decide)]
  rfl
private theorem mixAtIndex (n j k : Nat) :
    (Form.ex0 3 (project (auxs n j)
      (mixRecord n k j (v 0) (v 2) (v 3)))).subst0 0 (.succ (v 0)) =
    .ex0 3 (project (auxs n j) (mixRecord n k j (.succ (v 0)) (v 2) (v 3))) := by
  simp only [Form.ex0,Form.subst0,show 3≠0 by decide,ite_false]
  rw [projectSubst _ _ _ _ (lowAux _ _ _ (by decide)),
      mixRecordSubst _ _ _ _ _ _ _ _ (by decide)]
  rfl
private theorem mixAtRecord (n j k : Nat) :
    (project (auxs n j) (mixRecord n k j (.succ (v 0)) (v 2) (v 3))).subst0 3 (v 4) =
      project (auxs n j) (mixRecord n k j (.succ (v 0)) (v 2) (v 4)) := by
  rw [projectSubst _ _ _ _ (lowAux _ _ _ (by decide)),
      mixRecordSubst _ _ _ _ _ _ _ _ (by decide)]
  rfl
/-- The actual next graph row gives the precise simultaneous old-coordinate instantiation. -/
theorem newRow {Γ : List Form} (n j k : Nat) (h : j+n<k)
    (data : D Γ (recordAt (.succ (v 0)) (v 2) (v 4)))
    (tuple : D Γ (body n k (v 2))) :
    D Γ (instantiate (coordRoster n j k) (row n j)) := by
  rw [rowMap _ _ _ h]
  change D Γ (.ex0 8 (.ex0 0 (.ex0 3 (project (auxs n j)
    (mixRecord n k j (v 0) (v 8) (v 3))))))
  apply ex0Intro (s:=v 2) (safeVarOfNoBind _ _ _ (by
    simp [Form.ex0,boundNums,projectBoundNames,mixRecordNoBind,lowAux n j 2 (by decide)]))
  rw [mixAtCode]
  apply ex0Intro (s:=.succ (v 0)) (safeNumSuccSelf _ _)
  rw [mixAtIndex]
  apply ex0Intro (s:=v 4) (safeVarOfNoBind _ _ _ (by
    simp [projectBoundNames,mixRecordNoBind,lowAux n j 4 (by decide)]))
  rw [mixAtRecord]
  have both := projectWitness (auxRoster n j k) (mixRecord n k j (.succ (v 0)) (v 2) (v 4))
    (auxRosterGoodMixed _ _ _ h _ _) (Γ:=Γ) (by
      simp only [mixRecord,instantiateAnd,auxMap _ _ _ _ h]
      have hr : instantiate (auxRoster n j k) (recordAt (.succ (v 0)) (v 2) (v 4)) =
        recordAt (.succ (v 0)) (v 2) (v 4) := by
        simp [recordAt,instantiateAnd,instantiatePair,instantiateMem,instantiateSucc,
          auxLow _ _ _ 0 (by decide),auxLow _ _ _ 2 (by decide),auxLow _ _ _ 4 (by decide)]
      rw [hr,auxLow _ _ _ 2 (by decide)]
      exact pair data tuple)
  rw [auxOld] at both
  exact both
#print axioms newRow
end L2Logic.RCA0.Least.TupleRows

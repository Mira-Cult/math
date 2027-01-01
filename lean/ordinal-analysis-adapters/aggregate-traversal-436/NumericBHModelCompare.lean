import NumericBHModelRanks

/-! Actual arbitrary-model comparator recurrence, with child comparisons
read from the genuine earlier cells of the pair course. -/
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
open scoped Classical
namespace NativeLongAsk.OrderSemantic.OpenAggregate.ModelBH
open NativeLongAsk.OrderSemantic.OpenAggregate
open NativeLongAsk.OrderSemantic.ModelAddress
open Aperture.Bridge Aperture.Code Aperture.PRA
open FiniteTrace.PRCourse
open NativeLongAsk.FinitePlan.Numeric
variable {M : Type} [Ops M] [Model M]
local notation "Z" => (Z:M)
local notation "O" => (O:M)

def belowFailureM (w b t state : M) :=
  earlier missingBelowPR (Packed.Rows.width w) (pairN w (pairN b (pairN t state)))

theorem missingBelowModel (w i b t state : M) :
    at2 missingBelowPR i (pairN w (pairN b (pairN t state)))=O ↔
      priorM t state (pairN (Packed.Rows.slot i w) b)≠O := by
  unfold missingBelowPR at2
  simp only [eqIfModel,threeCompModel,tupleLookupEval,oneE,fE,gE,Equations.proj,constantModel,Equations.zero,
    Aperture.PRA.push,Fin.cases_zero,Fin.cases_succ,fstPair,sndPair,bhPreviousModel]
  have e : Fin.cases i (push (pairN w (pairN b (pairN t state))) Fin.elim0) 1=pairN w (pairN b (pairN t state)) := rfl
  rw [e,fstPair,sndPair,fstPair,sndPair,bhPreviousModel]
  change (if priorM t state (pairN (Packed.Rows.slot i w) b)=O then Z else O)=O ↔ _
  by_cases h:priorM t state (pairN (Packed.Rows.slot i w) b)=O <;> simp [h,zeroNeOne]

theorem belowFailureZero (w b t state : M) :
    belowFailureM w b t state=Z ↔ ∀ i,i<ₚ Packed.Rows.width w→priorM t state (pairN (Packed.Rows.slot i w) b)=O := by
  unfold belowFailureM
  rw [earlierZeroIff]
  constructor
  · intro h i hi
    apply Classical.byContradiction
    intro he
    exact h i hi ((missingBelowModel _ _ _ _ _).mpr he)
  · intro h i hi he
    exact (missingBelowModel _ _ _ _ _).mp he (h i hi)

theorem belowFailureOne (w b t state : M) :
    belowFailureM w b t state=O ↔ ∃ i,i<ₚ Packed.Rows.width w∧priorM t state (pairN (Packed.Rows.slot i w) b)≠O := by
  unfold belowFailureM
  rw [earlierOneIff]
  exact exists_congr (fun i=>and_congr_right (fun _=>missingBelowModel _ _ _ _ _))

def traceStepM (a b t state : M) :=
  eval4M flatLabelPairPR (labelM a) (labelM b)
    (crossRanksM bhPreviousPR (Packed.Rows.width (argsM a)) (argsM a) (argsM b) (pairN t state))
    (crossRanksM bhPreviousPR (Packed.Rows.width (argsM b)) (argsM b) (argsM a) (pairN t state))

def traceCmpM (a b : M) :=
  eval4M flatLabelPairPR (labelM a) (labelM b)
    (crossRanksM actualLessPR3 (Packed.Rows.width (argsM a)) (argsM a) (argsM b) Z)
    (crossRanksM actualLessPR3 (Packed.Rows.width (argsM b)) (argsM b) (argsM a) Z)

theorem compareStepModel (t state : M) :
    at2 bhCompareStep t state=O ↔
      F t≠Z∧G t≠Z∧
      ((traceStepM (F t) (G t) t state=O∧
        ∀ i,i<ₚ Packed.Rows.width (argsM (F t))→priorM t state (pairN (Packed.Rows.slot i (argsM (F t))) (G t))=O) ∨
       ∃ j,j<ₚ Packed.Rows.width (argsM (G t))∧priorM t state (pairN (Packed.Rows.slot j (argsM (G t))) (F t))≠O) := by
  unfold bhCompareStep at2 allBelowPR someNotBelowPR TraversalPosition.width
  simp only [chooseModel,eqIfModel,fourCompModel,tupleLookupEval,oneE,fE,gE,pairE,constantModel,Equations.zero,
    Equations.proj,Aperture.PRA.push,Fin.cases_zero,Fin.cases_succ,labelEval,argsEval,twoE]
  change (if F t=Z then Z else if G t=Z then Z else
      if traceStepM (F t) (G t) t state=O then
        if (if belowFailureM (argsM (F t)) (G t) t state=Z then O else Z)=O then O
        else belowFailureM (argsM (G t)) (F t) t state
      else belowFailureM (argsM (G t)) (F t) t state)=O ↔ _
  by_cases ha:F t=Z
  · simp [ha,zeroNeOne]
  by_cases hb:G t=Z
  · simp [hb,ha,zeroNeOne]
  simp only [ha,hb,ite_false,not_false_eq_true,true_and]
  by_cases ht:traceStepM (F t) (G t) t state=O
  · rw [ite_eq_left ht]
    by_cases he:belowFailureM (argsM (F t)) (G t) t state=Z
    · rw [ite_eq_left he,ite_eq_left rfl]
      have h := (belowFailureZero _ _ _ _).mp he
      simp [ha,hb,ht]
      exact Or.inl h
    · rw [ite_eq_right he,ite_eq_right zeroNeOne,belowFailureOne]
      have h:=fun h=>(he ((belowFailureZero _ _ _ _).mpr h))
      simp [ha,hb,ht]
      intro he'
      exact (h he').elim
  · rw [ite_eq_right ht,belowFailureOne]
    simp [ha,hb,ht]

theorem pairLeftLt {x a b : M} (h : x<ₚ a) : pairN x b<ₚ pairN a b :=
  pairSumStrict (by unfold LTh;rw [←addSucc];exact leAddRight h b)
theorem pairRightLt {x a b : M} (h : x<ₚ b) : pairN a x<ₚ pairN a b :=
  pairSumStrict (by unfold LTh;rw [←addS];exact leAddLeft a h)
theorem pairReverseLt {x a b : M} (h : x<ₚ b) : pairN x a<ₚ pairN a b :=
  pairSumStrict (by rw [addComm x a];unfold LTh;rw [←addS];exact leAddLeft a h)

theorem crossPriorRanks (a b : M) (ha : a≠Z) (hb : b≠Z) :
    crossRanksM bhPreviousPR (Packed.Rows.width (argsM a)) (argsM a) (argsM b)
      (pairN (pairN a b) (tableM bhCompareStep (pairN a b))) =
      crossRanksM actualLessPR3 (Packed.Rows.width (argsM a)) (argsM a) (argsM b) Z := by
  apply crossRanksCongr
  intro i hi j hj
  rw [actualLessModel,earlierPairModel]
  apply pairSumStrict
  rw [addComm (Packed.Rows.slot i (argsM b)) (Packed.Rows.slot j (argsM a))]
  have h₁:=nodeSlotLt ha hj
  have h₂:=nodeSlotLt hb hi
  unfold LTh
  rw [←addSucc]
  exact leTrans (leAddRight h₁ _) (leAddLeft _ (leTrans (leStep _) h₂))

theorem crossPriorRanksRev (a b : M) (ha : a≠Z) (hb : b≠Z) :
    crossRanksM bhPreviousPR (Packed.Rows.width (argsM b)) (argsM b) (argsM a)
      (pairN (pairN a b) (tableM bhCompareStep (pairN a b))) =
      crossRanksM actualLessPR3 (Packed.Rows.width (argsM b)) (argsM b) (argsM a) Z := by
  apply crossRanksCongr
  intro i hi j hj
  rw [actualLessModel,earlierPairModel]
  apply pairSumStrict
  have h₁:=nodeSlotLt ha hi
  have h₂:=nodeSlotLt hb hj
  unfold LTh
  rw [←addSucc]
  exact leTrans (leAddRight h₁ _) (leAddLeft _ (leTrans (leStep _) h₂))

theorem compareLocalModel (a b : M) :
    lessM a b=O ↔ a≠Z∧b≠Z∧
      ((traceCmpM a b=O∧∀ i,i<ₚ Packed.Rows.width (argsM a)→lessM (Packed.Rows.slot i (argsM a)) b=O) ∨
      ∃ j,j<ₚ Packed.Rows.width (argsM b)∧lessM (Packed.Rows.slot j (argsM b)) a≠O) := by
  rw [lessCourse,courseEqM,compareStepModel,fstPair,sndPair]
  constructor
  · rintro ⟨ha,hb,h⟩
    refine ⟨ha,hb,?_⟩
    rcases h with ⟨hr,h⟩|⟨j,hj,hn⟩
    · left
      refine ⟨?_,?_⟩
      · unfold traceCmpM traceStepM at *
        rwa [crossPriorRanks a b ha hb,crossPriorRanksRev a b ha hb] at hr
      · intro i hi
        have v:=h i hi
        rw [priorEarlier _ _ _ (pairLeftLt (nodeSlotLt ha hi)),←lessCourse] at v
        exact v
    · right;refine ⟨j,hj,?_⟩
      rw [priorEarlier _ _ _ (pairReverseLt (nodeSlotLt hb hj)),←lessCourse] at hn
      exact hn
  · rintro ⟨ha,hb,h⟩
    refine ⟨ha,hb,?_⟩
    rcases h with ⟨hr,h⟩|⟨j,hj,hn⟩
    · left
      refine ⟨?_,?_⟩
      · unfold traceCmpM traceStepM at *
        rwa [crossPriorRanks a b ha hb,crossPriorRanksRev a b ha hb]
      · intro i hi
        rw [priorEarlier _ _ _ (pairLeftLt (nodeSlotLt ha hi)),←lessCourse]
        exact h i hi
    · right;refine ⟨j,hj,?_⟩
      rw [priorEarlier _ _ _ (pairReverseLt (nodeSlotLt hb hj)),←lessCourse]
      exact hn

#print axioms compareLocalModel
end NativeLongAsk.OrderSemantic.OpenAggregate.ModelBH


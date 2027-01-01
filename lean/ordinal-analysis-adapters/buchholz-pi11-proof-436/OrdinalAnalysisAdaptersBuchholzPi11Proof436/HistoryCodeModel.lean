import OrdinalAnalysisAdaptersBuchholzPi11Proof436.HistoryRunAppendModel
import ParameterFreeReadersCoding.HistoryConeCode
set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 2500000
namespace Aperture.PRA.ParameterFreeHistoryModel
open Aperture.Bridge Aperture.Code Aperture.PRA Aperture.PRA.Packed Aperture.PRA.Packed.Rows Aperture.PRA.ParameterFreePathModel
open ParameterFreeReaders.Numeric (runtimePR legalPR historyPR paddedComparePR augmentedHistoryPR wordComparePR)
open ParameterFreeReaders.Numeric.HistoryCone (validPR reachPR childPR endpointPR conePR prefixPR firstLabelPR branchPR outsidePR)
open ParameterFreeReaders.PackedWords (lengthPR appendPR)
open scoped Aperture.PRA.Packed
attribute [local instance] Classical.propDecidable
variable {M : Type} [Ops M] [Model M]

def validM (p : PR 3) (t : ParameterFreeReaders.Term) (h : M) := h≠Z ∧ at1 (legalPR p t) (P h)≠Z
def reachM (p : PR 3) (t : ParameterFreeReaders.Term) (h c : M) := h≠Z ∧ at1 (legalPR p t) (P h)=S c
def childM (h i : M) := S (appendM (P h) (consN i Z))
def prefixModel (h z : M) := ∃ w : M, P z=appendM (P h) w
def coneM (p : PR 3) (t : ParameterFreeReaders.Term) (h z : M) := validM p t h ∧ validM p t z ∧ prefixModel h z
def branchM (p : PR 3) (t : ParameterFreeReaders.Term) (h z i : M) := coneM p t (childM h i) z
def lowerM (p : PR 3) (t : ParameterFreeReaders.Term) (z h : M) := at2 (augmentedHistoryPR p t) z h=S Z
def outsideM (p : PR 3) (t : ParameterFreeReaders.Term) (h z : M) := lowerM p t z h ∧ ¬coneM p t h z

theorem validEval (p : PR 3) (t : ParameterFreeReaders.Term) (h : M) :
    at1 (validPR p t) h=if validM p t h then S Z else Z := by
  unfold at1 validPR validM
  simp only [chooseE,oneE,Equations.proj,push,Fin.cases_zero,predE,incE,Equations.zero]
  by_cases h0:h=Z
  · simp [h0,condZ]
  · rw [condNZ h0]
    by_cases hv:at1 (legalPR p t) (P h)=Z
    · change cond (at1 (legalPR p t) (P h)) Z (S Z)=_
      simp [h0,hv,condZ]
    · change cond (at1 (legalPR p t) (P h)) Z (S Z)=_
      simp [h0,hv,condNZ hv]

theorem reachEval (p : PR 3) (t : ParameterFreeReaders.Term) (h c : M) :
    at2 (reachPR p t) h c=if reachM p t h c then S Z else Z := by
  unfold at2 reachPR reachM
  simp only [chooseE,oneE,Equations.proj,push,Fin.cases_zero,Fin.cases_succ,predE,incE,Equations.zero,eqIfE']
  change cond h Z (if at1 (legalPR p t) (P h)=S c then S Z else Z)=_
  by_cases h0:h=Z
  · simp [h0,condZ]
  · simp [h0,condNZ h0]

theorem childEval (h i : M) : at2 childPR h i=childM h i := by
  unfold childM at2 childPR
  simp only [incE,twoE,oneE,predE,pairE,Equations.proj,push,Fin.cases_zero,Fin.cases_succ,Equations.zero]
  rfl

theorem endpointEval (p : PR 3) (t : ParameterFreeReaders.Term) (h : M) :
    at1 (endpointPR p t) h=P (at1 (legalPR p t) (P h)) := by
  unfold at1 endpointPR
  simp only [oneE,predE,Equations.proj,push,Fin.cases_zero]
  rfl

theorem prefixEval (h z : M) : at2 prefixPR h z=if prefixModel h z then S Z else Z := by
  have e : at2 prefixPR h z=if appendM (P h) (drop (width (P h)) (P z))=P z then S Z else Z := by
    unfold at2 prefixPR
    simp only [eqIfE',twoE,oneE,predE,iterE,incE,Equations.zero,Equations.proj,push,Fin.cases_zero,Fin.cases_succ]
    change (if appendM (P h) (drop (at1 lengthPR (P h)) (P z))=P z then S Z else Z)=_
    rw [lengthM]
  rw [e]
  have he : appendM (P h) (drop (width (P h)) (P z))=P z ↔ prefixModel h z := by
    constructor
    · intro h;exact ⟨_,h.symm⟩
    · rintro ⟨r,hr⟩;rw [hr,dropAppend]
  rw [he]

theorem coneEval (p : PR 3) (t : ParameterFreeReaders.Term) (h z : M) :
    at2 (conePR p t) h z=if coneM p t h z then S Z else Z := by
  unfold at2 conePR coneM
  simp only [chooseE,oneE,Equations.proj,push,Fin.cases_zero,Fin.cases_succ,Equations.zero]
  change cond (at1 (validPR p t) h) Z (cond (at1 (validPR p t) z) Z (at2 prefixPR h z))=_
  rw [validEval,validEval,prefixEval]
  by_cases hh:validM p t h <;> by_cases hz:validM p t z <;> simp [hh,hz,condZ,condS]

theorem labelEval (h z : M) : at2 firstLabelPR h z=head (drop (width (P h)) (P z)) := by
  unfold at2 firstLabelPR
  simp only [headE,twoE,oneE,predE,iterE,Equations.proj,push,Fin.cases_zero,Fin.cases_succ]
  change head (drop (at1 lengthPR (P h)) (P z))=_
  rw [lengthM]

theorem branchEval (p : PR 3) (t : ParameterFreeReaders.Term) (h z i : M) :
    eval (branchPR p t) (push h (push z (push i Fin.elim0)))=if branchM p t h z i then S Z else Z := by
  unfold branchPR branchM
  simp only [twoE,Equations.proj,push,Fin.cases_zero,Fin.cases_succ]
  change at2 (conePR p t) (at2 childPR h i) z=_
  rw [childEval,coneEval]

theorem historyEval (p : PR 3) (t : ParameterFreeReaders.Term) (y x : M) :
    at2 (historyPR p t) y x=
      if at1 (legalPR p t) y=Z then
        if at1 (legalPR p t) x=Z then (if y<ₚ x then S Z else Z) else S Z
      else if at1 (legalPR p t) x=Z then Z else kbM y x := by
  unfold at2 historyPR paddedComparePR
  simp only [chooseE,oneE,Equations.proj,push,Fin.cases_zero,Fin.cases_succ,incE,Equations.zero,twoE,ltIfE]
  change cond (at1 (legalPR p t) y) (cond (at1 (legalPR p t) x) (if y<ₚ x then S Z else Z) (S Z))
    (cond (at1 (legalPR p t) x) Z (kbM y x))=_
  by_cases hy:at1 (legalPR p t) y=Z <;> by_cases hx:at1 (legalPR p t) x=Z <;> simp [hy,hx,condZ,condNZ]

theorem augmentedEval (p : PR 3) (t : ParameterFreeReaders.Term) (y x : M) :
    at2 (augmentedHistoryPR p t) y x=if y=Z then Z else if x=Z then S Z else at2 (historyPR p t) (P y) (P x) := by
  unfold at2 augmentedHistoryPR
  simp only [chooseE,oneE,twoE,predE,Equations.proj,push,Fin.cases_zero,Fin.cases_succ,incE,Equations.zero]
  change cond y Z (cond x (S Z) (at2 (historyPR p t) (P y) (P x)))=_
  by_cases hy:y=Z <;> by_cases hx:x=Z <;> simp [hy,hx,condZ,condNZ] <;> rfl

theorem lowerZeroOne (p : PR 3) (t : ParameterFreeReaders.Term) (y x : M) :
    at2 (augmentedHistoryPR p t) y x=Z ∨ at2 (augmentedHistoryPR p t) y x=S Z := by
  rw [augmentedEval];split
  · exact Or.inl rfl
  · split
    · exact Or.inr rfl
    · rw [historyEval];split <;> split
      · split <;> simp
      · exact Or.inr rfl
      · exact Or.inl rfl
      · exact kbZeroOne _ _

theorem outsideEval (p : PR 3) (t : ParameterFreeReaders.Term) (h z : M) :
    at2 (outsidePR p t) h z=if outsideM p t h z then S Z else Z := by
  unfold at2 outsidePR outsideM lowerM
  simp only [chooseE,twoE,Equations.proj,push,Fin.cases_zero,Fin.cases_succ,incE,Equations.zero]
  change cond (at2 (augmentedHistoryPR p t) z h) Z (cond (at2 (conePR p t) h z) (S Z) Z)=_
  rw [coneEval]
  rcases lowerZeroOne p t z h with he|he <;> by_cases hc:coneM p t h z <;> simp [he,hc,condZ,condS,Equations.nz]

#print axioms validEval
#print axioms coneEval
#print axioms branchEval
#print axioms augmentedEval
#print axioms outsideEval
end Aperture.PRA.ParameterFreeHistoryModel

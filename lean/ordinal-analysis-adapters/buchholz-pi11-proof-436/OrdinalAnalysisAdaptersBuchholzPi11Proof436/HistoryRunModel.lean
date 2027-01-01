import OrdinalAnalysisAdaptersBuchholzPi11Proof436.HistoryWordOrderModel
import OrdinalAnalysisAdaptersBuchholzPi11Proof436.RuntimeNumerals
import ParameterFreeReadersCoding.HistoryConeCode
set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096
namespace Aperture.PRA.ParameterFreeHistoryModel
open Aperture.Bridge Aperture.Code Aperture.PRA Aperture.PRA.Packed Aperture.PRA.Packed.Rows Aperture.PRA.ParameterFreePathModel
open ParameterFreeReaders.Numeric (runtimePR runScanStepPR legalPR configCode)
open scoped Aperture.PRA.Packed
attribute [local instance] Classical.propDecidable
variable {M : Type} [Ops M] [Model M]

def hrun (p : PR 3) (i w v : M) := Aperture.PRA.Packed.run (runScanStepPR p) i (pairN w v)

theorem runStep (p : PR 3) (w v : M) : at1 (runScanStepPR p) (pairN w v)=
    if w=Z ∨ v=Z then pairN w v else pairN (tail w) (at2 (runtimePR p) (P v) (head w)) := by
  unfold at1 runScanStepPR
  simp only [chooseE,oneE,fE,gE,push,Equations.proj,Fin.cases_zero,fstPair,sndPair,
    pairE,tailE,headE,twoE,predE]
  by_cases hw:w=Z
  · simp [hw,condZ]
  · by_cases hv:v=Z
    · simp [hw,hv,condNZ hw,condZ]
    · simp [hw,hv,condNZ hw,condNZ hv,at2]

theorem runFrozen (p : PR 3) (w v : M) (h:w=Z ∨ v=Z) :
    at1 (runScanStepPR p) (pairN w v)=pairN w v := by rw [runStep,ite_eq_left h]

def runMeasurePR : PR 1 := chooseZero (one first (.proj 0)) .zero
  (chooseZero (one second (.proj 0)) .zero (one first (.proj 0)))

theorem runMeasureM (w v : M) : at1 runMeasurePR (pairN w v)=cond w Z (cond v Z w) := by
  unfold at1 runMeasurePR
  simp only [chooseE,oneE,fE,gE,push,Equations.proj,Fin.cases_zero,fstPair,sndPair,Equations.zero]

theorem runProgress (p : PR 3) (s : M) : at1 (runScanStepPR p) s=s ∨
    at1 runMeasurePR (at1 (runScanStepPR p) s)<ₚ at1 runMeasurePR s := by
  have e:s=pairN (F s) (G s):=(decodePair s).symm
  let w:=F s
  let v:=G s
  change s=pairN w v at e
  rw [e,runStep]
  by_cases hw:w=Z
  · left;simp [hw]
  · by_cases hv:v=Z
    · left;simp [hv]
    · right
      rw [ite_eq_right (show ¬(w=Z ∨ v=Z) from fun e=>e.elim hw hv),runMeasureM,runMeasureM,condNZ hw,condNZ hv]
      by_cases ht:tail w=Z
      · rw [ht,condZ];exact leTrans (leSucc (leZ _)) (shortTail hw)
      · rw [condNZ ht]
        by_cases hn:at2 (runtimePR p) (P v) (head w)=Z
        · rw [hn,condZ];exact leTrans (leSucc (leZ _)) (shortTail hw)
        · rw [condNZ hn];exact shortTail hw

def runValue (p : PR 3) (w v : M) := G (hrun p w w v)

theorem runValueNil (p : PR 3) (v : M) : runValue p Z v=v := by rw [runValue,hrun,runZ,sndPair]

theorem runValueZero (p : PR 3) (w : M) : runValue p w Z=Z := by
  unfold runValue hrun
  rw [runStable (runFrozen p w Z (Or.inr rfl)),sndPair]

theorem runValueCons (p : PR 3) (a w v : M) (hv:v≠Z) :
    runValue p (consN a w) v=runValue p w (at2 (runtimePR p) (P v) a) := by
  unfold runValue hrun
  rw [show consN a w = S (pairN a w) from rfl,runFirst,runStep]
  have hw:consN a w≠Z := Equations.nz _
  rw [show S (pairN a w)=consN a w from rfl,
    ite_eq_right (show ¬(consN a w=Z ∨ v=Z) from fun e=>e.elim hw hv),tailCons,headCons]
  let u := at2 (runtimePR p) (P v) a
  change G (Aperture.PRA.Packed.run (runScanStepPR p) (pairN a w) (pairN w u)) = G (Aperture.PRA.Packed.run (runScanStepPR p) w (pairN w u))
  by_cases hz:w=Z
  · rw [hz,runStable (runFrozen p Z u (Or.inl rfl)),runZ]
  · by_cases hu:u=Z
    · rw [hu,runStable (runFrozen p w Z (Or.inr rfl)),runStable (runFrozen p w Z (Or.inr rfl))]
    · have hμ : at1 runMeasurePR (pairN w u)=w := by rw [runMeasureM,condNZ hz,condNZ hu]
      rw [measurePad (runScanStepPR p) runMeasurePR (runProgress p) _ _ (by rw [hμ];exact lePred (consGrows a w)),hμ]

theorem hrunWordIf (p : PR 3) (w v i : M) : G (hrun p i w v)≠Z → F (hrun p i w v)=drop i w := by
  refine Model.induction (fun i => G (hrun p i w v)≠Z → F (hrun p i w v)=drop i w) (by unfold hrun drop;pra_matrix) ?_ ?_ i
  · rw [hrun,runZ,fstPair,dropZ];simp
  · intro n ih
    rw [hrun,runS]
    let s := hrun p n w v
    change G (at1 (runScanStepPR p) s)≠Z → F (at1 (runScanStepPR p) s)=drop (S n) w
    have e:s=pairN (F s) (G s):=(decodePair s).symm
    conv => lhs;lhs;rw [e,runStep]
    conv => rhs;lhs;rhs;rw [e,runStep]
    by_cases hg:G s=Z
    · simp [hg,sndPair]
    · have he:F s=drop n w := ih hg
      by_cases hf:F s=Z
      · rw [ite_eq_left (Or.inl hf),sndPair,fstPair,he,dropS]
        rw [←he,hf,tail,predZ,sndZ]
        simp
      · rw [ite_eq_right (show ¬(F s=Z ∨ G s=Z) from fun e=>e.elim hf hg),fstPair,he,dropS]
        simp

theorem hrunFrozenAtWidth (p : PR 3) (w v : M) :
    at1 (runScanStepPR p) (hrun p (width w) w v)=hrun p (width w) w v := by
  let s:=hrun p (width w) w v
  change at1 (runScanStepPR p) s=s
  have e:s=pairN (F s) (G s):=(decodePair s).symm
  by_cases hz:G s=Z
  · calc
      at1 (runScanStepPR p) s = at1 (runScanStepPR p) (pairN (F s) (G s)) := congrArg _ e
      _ = pairN (F s) (G s) := runFrozen p _ _ (Or.inr hz)
      _ = s := e.symm
  · have hw:F s=Z := (hrunWordIf p w v _ hz).trans (widthEnd w)
    calc
      at1 (runScanStepPR p) s = at1 (runScanStepPR p) (pairN (F s) (G s)) := congrArg _ e
      _ = pairN (F s) (G s) := runFrozen p _ _ (Or.inl hw)
      _ = s := e.symm

theorem runValueWidth (p : PR 3) (w v : M) : runValue p w v=G (hrun p (width w) w v) := by
  unfold runValue hrun
  exact congrArg G (pad rfl (hrunFrozenAtWidth p w v) (widthLe w))

def initialM (t : ParameterFreeReaders.Term) : M := lit (configCode (.eval t [] .done)+1)

theorem constantM {n : Nat} (k : Nat) (xs : Fin n→M) : eval (constant k) xs=lit k := by
  induction k with
  | zero => exact Equations.zero _
  | succ k ih => rw [constant,incE,ih];rfl

theorem legalM (p : PR 3) (t : ParameterFreeReaders.Term) (w : M) :
    at1 (legalPR p t) w=runValue p w (initialM t) := by
  unfold at1 legalPR runValue hrun initialM
  simp only [oneE,gE,twoE,iterE,pairE,Equations.proj,push,Fin.cases_zero,constantM]

#print axioms runStep
#print axioms runValueCons
#print axioms hrunWordIf
#print axioms runValueWidth
end Aperture.PRA.ParameterFreeHistoryModel

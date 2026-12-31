
import ParameterFreeReadersCoding.RuntimeCode

namespace ParameterFreeReaders.Numeric
open Aperture.Bridge Aperture.Code Aperture.KB Aperture.Batch

def runScanState (w s : Nat) := encode w s

def runScanStep (p : PR 3) (s : Nat) : Nat :=
  let w := (Aperture.Batch.decode s).1
  let v := (Aperture.Batch.decode s).2
  if w=0 ∨ v=0 then s
  else runScanState (Aperture.Batch.decode (w-1)).2
    (test (runtimePR p) (v-1) (Aperture.Batch.decode (w-1)).1)

def runScanStepPR (p : PR 3) : PR 1 :=
  let s : PR 1 := .proj 0
  let w := one first s
  let v := one second s
  chooseZero w s (chooseZero v s
    (pair (tl w) (two (runtimePR p) (one pred v) (hd w))))

theorem runScanStepExact (p : PR 3) (s : Nat) :
    unary (runScanStepPR p) s=runScanStep p s := by
  change (runScanStepPR p).eval (cons s Fin.elim0)=_
  unfold runScanStepPR runScanStep runScanState
  simp only [runChoose,runOne,runFirst,runSecond,runPair,runTl,runPred,runTwo,runHd]
  simp only [PR.eval,cons]
  by_cases hw : (Aperture.Batch.decode s).1=0 <;>
    by_cases hv : (Aperture.Batch.decode s).2=0 <;> simp [hw,hv]

theorem runScanFrozen (p : PR 3) (w v : Nat) (h : w=0 ∨ v=0) :
    runScanStep p (runScanState w v)=runScanState w v := by
  simp [runScanStep,runScanState,decoded,h]

theorem runScanCorrect (p : PR 3) (c : Config) (w : List Nat) (fuel : Nat)
    (hf : w.length≤fuel) :
    (Aperture.Batch.decode (loop (runScanStep p) fuel
      (runScanState (pack w) (configCode c+1)))).2 =
      optionCode (run (dispatch p) c w) := by
  induction w generalizing c fuel with
  | nil =>
    rw [show pack []=0 from rfl,frozen (runScanFrozen p _ _ (Or.inl rfl))]
    simp [runScanState,decoded,run,optionCode]
  | cons i w ih =>
    cases fuel with
    | zero => simp at hf
    | succ fuel =>
      rw [loopStep]
      have he : runScanStep p (runScanState (pack (i::w)) (configCode c+1)) =
          runScanState (pack w) (optionCode (next (dispatch p) c i)) := by
        simp [runScanStep,runScanState,decoded,pack,runtimeExact]
      rw [he]
      cases h : next (dispatch p) c i with
      | none =>
        simp only [optionCode]
        rw [frozen (runScanFrozen p _ _ (Or.inr rfl))]
        simp [runScanState,decoded,run,h]
      | some d =>
        simpa [optionCode,run,h] using ih d fuel (by simp at hf; omega)

def legalPR (p : PR 3) (t : Term) : PR 1 :=
  let w : PR 1 := .proj 0
  let s := constant (configCode (.eval t [] .done)+1)
  one second (two (iterate (runScanStepPR p)) w (pair w s))

theorem legalPRExact (p : PR 3) (t : Term) (n : Nat) :
    unary (legalPR p t) n=optionCode (run (dispatch p) (.eval t [] .done) (unpack n)) := by
  unfold unary legalPR
  simp only [runOne,runSecond,runTwo,runPair,constantEval]
  change (Aperture.Batch.decode (test (iterate (runScanStepPR p)) n
    (runScanState n (configCode (.eval t [] .done)+1)))).2 = _
  rw [runIterate,show unary (runScanStepPR p) = runScanStep p from funext (runScanStepExact p)]
  have h := runScanCorrect p (.eval t [] .done) (unpack n) n
    (by simpa [pack_unpack] using packedLength (unpack n))
  rwa [pack_unpack] at h

theorem legalPRDecides (p : PR 3) (t : Term) (n : Nat) :
    unary (legalPR p t) n=0 ↔ decode (dispatch p) t n=none := by
  rw [legalPRExact]
  have hopt (x : Option Config) : optionCode x=0 ↔ x=none := by
    cases x <;> simp [optionCode]
  rw [hopt]
  unfold Numeric.decode decodeLegal
  by_cases h : valid (dispatch p) (.eval t [] .done) (unpack n)=true
  · simp [h]
    unfold valid at h
    intro hnone
    rw [hnone] at h
    contradiction
  · simp [h]
    unfold valid at h
    cases he : run (dispatch p) (.eval t [] .done) (unpack n) <;> simp_all

/-- Actual primitive-recursive numerical history-order presentation
for a reader with a supplied literal PR3 dispatcher. No assumed validity
test or termination oracle remains. -/
def historyPR (p : PR 3) (t : Term) : PR 2 := paddedComparePR (legalPR p t)

theorem historyPRExact (p : PR 3) (t : Term) (n m : Nat) :
    test (historyPR p t) n m=1 ↔ compare (dispatch p) t n m=true :=
  paddedCompareExact _ _ _ (legalPRDecides p t) n m

theorem historyPRWellFounded (p : PR 3) {t a} (h : Typed [] t a) :
    WellFounded (fun n m => test (historyPR p t) n m=1) :=
  Subrelation.wf (fun h' => (historyPRExact p t _ _).mp h') (compare_wf h (dispatch p))

theorem positiveHistoryPRWellFounded (p : PR 3) {D t a}
    (bank : Acyclic D) (h : PositiveTyped D [] t a) :
    WellFounded (fun n m => test (historyPR p t) n m=1) :=
  Subrelation.wf (fun h' => (historyPRExact p t _ _).mp h')
    (positive_compare_wf bank h (dispatch p))

#print axioms runtimeExact
#print axioms legalPRDecides
#print axioms historyPRExact
#print axioms historyPRWellFounded
#print axioms positiveHistoryPRWellFounded

end ParameterFreeReaders.Numeric


namespace ParameterFreeReaders.Numeric
open Aperture.Bridge Aperture.Code

/-- A finite roster of literal binary primitives always has the
single PR3 dispatcher required by the runtime compiler. Missing
operation codes return zero. -/
def dispatcher (ps : List (PR 2)) : PR 3 :=
  switch (.proj 0) 0 (ps.map fun q => two q (.proj 1) (.proj 2))

theorem dispatcherExact (ps : List (PR 2)) (c a b : Nat) :
    dispatch (dispatcher ps) c a b =
      ((ps[c]?).map (fun q => test q a b)).getD 0 := by
  unfold dispatcher dispatch
  rw [switchEval]
  simp only [PR.eval,cons,Fin.cases_zero,Nat.not_lt_zero,
    ite_false,Nat.sub_zero,List.getElem?_map,Option.map_map]
  cases ps[c]? with
  | none => rfl
  | some q =>
    simp only [Option.map_some, Option.getD_some, Function.comp_apply]
    rw [runTwo]
    rfl

#print axioms dispatcherExact

end ParameterFreeReaders.Numeric

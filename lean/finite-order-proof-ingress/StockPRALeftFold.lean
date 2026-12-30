import StockPRAPairRaw
import OriginalSeedRecoder.Arithmetic.PRALoop

/-! Bounded left fold with arbitrary PR state action, not an add-only
score. Supports an error-tagged exact result-depth prescan. -/
set_option autoImplicit false
set_option warningAsError true
namespace Aperture.PRA.StockLeftFold
open Bridge Code StockPairRaw
variable {M : Type} [Ops M] [Model M]

def advance (step : PR 2) : PR 1 :=
  let w := one first (.proj 0)
  let a := one second (.proj 0)
  chooseZero w (.proj 0) (pair (tl w) (two step a (hd w)))

def scan (step : PR 2) (i w a : M) := run (advance step) i (pairN w a)
def out (step : PR 2) (w a : M) := G (scan step w w a)

theorem step_eval (step : PR 2) (s : M) :
    at1 (advance step) s =
      cond (F s) s (pairN (tail (F s)) (at2 step (G s) (head (F s)))) := by
  unfold at1 advance
  simp only [chooseE,oneE,Equations.proj,pairE,tailE,headE,twoE]
  rfl

theorem state_step (step : PR 2) (n w a : M) :
    scan step (S n) w a =
      cond (F (scan step n w a)) (scan step n w a)
        (pairN (tail (F (scan step n w a)))
          (at2 step (G (scan step n w a)) (head (F (scan step n w a))))) := by
  unfold scan
  rw [runS,step_eval]

theorem remaining (step : PR 2) (i w a : M) :
    F (scan step i w a) ≠ Z → F (scan step i w a) ⊕ₚ i ≤ₚ w := by
  refine Model.induction (fun i => F (scan step i w a) ≠ Z →
    F (scan step i w a) ⊕ₚ i ≤ₚ w) ?_ ?_ ?_ i
  · unfold scan run F LEq
    pra_matrix
  · intro _
    rw [scan,runZ,fstPair,addZ]
    exact leR _
  · intro i h old
    rw [state_step] at old ⊢
    by_cases z : F (scan step i w a) = Z
    · rw [z,condZ] at old
      exact False.elim (old z)
    · rw [condNZ z,fstPair,addS,← addSucc]
      have smaller : S (tail (F (scan step i w a))) ≤ₚ F (scan step i w a) := by
        have p := consGrows (head (F (scan step i w a))) (tail (F (scan step i w a)))
        rw [cons_eta _ z] at p
        exact p
      exact leTrans (leAddRight smaller i) (h z)

theorem exhausted (step : PR 2) (w a : M) : F (scan step w w a) = Z := by
  by_cases z : F (scan step w w a) = Z
  · exact z
  · have h := remaining step w w a z
    have e := pos z
    rw [← e,addSucc] at h
    exact False.elim (notLT w (leTrans (leSucc (leParts' _ _)) h))

theorem padded (step : PR 2) (i w a : M) (h : w ≤ₚ i) :
    scan step i w a = scan step w w a := by
  unfold scan
  apply pad rfl ?_ h
  rw [step_eval,show F (run (advance step) w (pairN w a)) = Z from exhausted step w a,condZ]

theorem out_zero (step : PR 2) (a : M) : out step Z a = a := by
  rw [out,scan,runZ,sndPair]

theorem out_cons (step : PR 2) (u w a : M) :
    out step (consN u w) a = out step w (at2 step a u) := by
  have e : scan step (consN u w) (consN u w) a =
      scan step (pairN u w) w (at2 step a u) := by
    unfold scan
    have split : consN u w = S Z ⊕ₚ pairN u w := by rw [consN,addSucc,addZero]
    conv => lhs; arg 2; rw [split]
    rw [runPlus,runS,runZ,step_eval,fstPair]
    have nz : consN u w ≠ Z := Equations.nz _
    rw [condNZ nz,headCons,tailCons,sndPair]
  rw [out,e,padded step _ _ _ (sndSmall _ _)]
  rfl

#print axioms out_cons
end Aperture.PRA.StockLeftFold

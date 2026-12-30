import OriginalSeedRecoder.Arithmetic.PRALoop
import StockPRAPairRaw

/-! A PR right-tail fold over a possibly nonstandard packed word, with
an all-model cons equation. No host List is extracted from the word. -/
set_option autoImplicit false
set_option warningAsError true
namespace Aperture.PRA.StockBoundedFold
open Bridge Code StockPairRaw
variable {M : Type} [Ops M] [Model M]

def addFld (score : PR 1) : PR 1 :=
  let w := one first (.proj 0)
  let a := one second (.proj 0)
  chooseZero w (.proj 0) (pair (tl w) (add a (one score (hd w))))

def scan (score : PR 1) (i w a : M) := run (addFld score) i (pairN w a)
def out (score : PR 1) (w : M) := G (scan score w w Z)

theorem step_eval (score : PR 1) (s : M) :
    at1 (addFld score) s =
      cond (F s) s (pairN (tail (F s)) (G s ⊕ₚ at1 score (head (F s)))) := by
  unfold at1 addFld
  simp only [chooseE,oneE,Equations.proj,pairE,tailE,headE,addE]
  rfl

theorem state_step (score : PR 1) (n w a : M) :
    scan score (S n) w a =
      cond (F (scan score n w a)) (scan score n w a)
        (pairN (tail (F (scan score n w a)))
          (G (scan score n w a) ⊕ₚ at1 score (head (F (scan score n w a))))) := by
  unfold scan
  rw [runS,step_eval]

theorem remaining (score : PR 1) (i w a : M) :
    F (scan score i w a) ≠ Z → F (scan score i w a) ⊕ₚ i ≤ₚ w := by
  refine Model.induction (fun i => F (scan score i w a) ≠ Z →
    F (scan score i w a) ⊕ₚ i ≤ₚ w) ?_ ?_ ?_ i
  · unfold scan run F LEq
    pra_matrix
  · intro _
    rw [scan,runZ,fstPair,addZ]
    exact leR _
  · intro i h old
    rw [state_step] at old ⊢
    by_cases z : F (scan score i w a) = Z
    · rw [z,condZ] at old
      exact False.elim (old z)
    · rw [condNZ z,fstPair,addS,← addSucc]
      have smaller : S (tail (F (scan score i w a))) ≤ₚ F (scan score i w a) := by
        have p := consGrows (head (F (scan score i w a))) (tail (F (scan score i w a)))
        rw [cons_eta _ z] at p
        exact p
      exact leTrans (leAddRight smaller i) (h z)

theorem exhausted (score : PR 1) (w a : M) : F (scan score w w a) = Z := by
  by_cases z : F (scan score w w a) = Z
  · exact z
  · have h := remaining score w w a z
    have e := pos z
    rw [← e,addSucc] at h
    exact False.elim (notLT w (leTrans (leSucc (leParts' _ _)) h))

theorem affine (score : PR 1) (i w a : M) :
    F (scan score i w a) = F (scan score i w Z) ∧
      G (scan score i w a) = a ⊕ₚ G (scan score i w Z) := by
  refine Model.induction (fun i =>
    F (scan score i w a) = F (scan score i w Z) ∧
    G (scan score i w a) = a ⊕ₚ G (scan score i w Z)) ?_ ?_ ?_ i
  · unfold scan run F G
    pra_matrix
  · simp only [scan,runZ,fstPair,sndPair,addZ,and_self]
  · intro i h
    rw [state_step,state_step,h.1]
    by_cases z : F (scan score i w Z) = Z
    · rw [z,condZ,condZ]
      exact h
    · rw [condNZ z,condNZ z,fstPair,fstPair,sndPair,sndPair,h.2,addAssoc]
      exact ⟨rfl,rfl⟩

theorem padded (score : PR 1) (i w a : M) (h : w ≤ₚ i) :
    scan score i w a = scan score w w a := by
  unfold scan
  apply pad rfl ?_ h
  rw [step_eval,show F (run (addFld score) w (pairN w a)) = Z from exhausted score w a,condZ]

theorem out_cons (score : PR 1) (a w : M) :
    out score (consN a w) = at1 score a ⊕ₚ out score w := by
  have e : scan score (consN a w) (consN a w) Z =
      scan score (pairN a w) w (at1 score a) := by
    unfold scan
    have split : consN a w = S Z ⊕ₚ pairN a w := by rw [consN,addSucc,addZero]
    conv => lhs; arg 2; rw [split]
    rw [runPlus,runS,runZ,step_eval,fstPair]
    have nz : consN a w ≠ Z := Equations.nz _
    rw [condNZ nz,headCons,tailCons,sndPair,addZero]
  rw [out,e,padded score _ _ _ (sndSmall _ _),(affine score w w (at1 score a)).2]
  rfl

#print axioms out_cons
end Aperture.PRA.StockBoundedFold

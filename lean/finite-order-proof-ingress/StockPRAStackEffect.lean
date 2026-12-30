import StockPRALeftFold
import StockPRAStackGo

set_option autoImplicit false
set_option warningAsError true
namespace Aperture.PRA.StockStackEffect
open Bridge Code
open StockIndexedUnifiedPRArithmetic (matchTag)
open StockWordFields (match_model)
open StockPairRaw (cons_eta)
open StockStackGo (lit_eq)
variable {M : Type} [Ops M] [Model M]
attribute [local instance] Classical.propDecidable

/-- Successor-tagged current result depth. Zero is the absorbing error.
A deferred bind requires one value but net effect zero when its
freshly queued job is included. -/
def effectPR : PR 2 :=
  let s := PR.proj 0
  let w := PR.proj 1
  let a := one pred s
  let u := chooseZero a .zero s
  let b := chooseZero (one pred a) .zero a
  chooseZero s .zero <|
    matchTag w 0 (inc s) (matchTag w 1 b (matchTag w 2 u (matchTag w 3 b
      (matchTag w 4 u (matchTag w 5 b (matchTag w 6 b u))))))

def roster (w q : M) : M := StockLeftFold.out effectPR w q

theorem roster_zero (q : M) : roster Z q = q := by
  unfold roster
  rw [StockLeftFold.out_zero]

theorem roster_cons (w r q : M) : roster (consN w r) q = roster r (at2 effectPR q w) := by
  unfold roster
  rw [StockLeftFold.out_cons]

theorem effect_error (w : M) : at2 effectPR Z w = Z := by
  unfold at2 effectPR
  rw [chooseE,Equations.proj]
  change cond Z _ _ = Z
  rw [condZ,Equations.zero]

theorem roster_error (w : M) : roster w Z = Z := by
  unfold roster StockLeftFold.out StockLeftFold.scan
  have keep : ∀ i : M, G (run (StockLeftFold.advance effectPR) i (pairN w Z)) = Z := by
    intro i
    refine Model.induction (fun t => G (run (StockLeftFold.advance effectPR) t (pairN w Z)) = Z)
      ?_ ?_ ?_ i
    · unfold G run
      pra_matrix
    · rw [runZ,sndPair]
    · intro i old
      rw [runS,StockLeftFold.step_eval]
      by_cases z : F (run (StockLeftFold.advance effectPR) i (pairN w Z)) = Z
      · rw [z,condZ]
        exact old
      · rw [condNZ z,sndPair,old,effect_error]
  exact keep w

theorem raw_effect (q w : M) :
    at2 effectPR q w = cond q Z
      (if StockWordFields.nth w 0 = lit 0 then S q else
       if StockWordFields.nth w 0 = lit 1 then cond (P (P q)) Z (P q) else
       if StockWordFields.nth w 0 = lit 2 then cond (P q) Z q else
       if StockWordFields.nth w 0 = lit 3 then cond (P (P q)) Z (P q) else
       if StockWordFields.nth w 0 = lit 4 then cond (P q) Z q else
       if StockWordFields.nth w 0 = lit 5 then cond (P (P q)) Z (P q) else
       if StockWordFields.nth w 0 = lit 6 then cond (P (P q)) Z (P q) else cond (P q) Z q) := by
  classical
  let v := push q (push w Fin.elim0)
  have p0 : v 0 = q := rfl
  have p1 : v 1 = w := rfl
  change eval effectPR v = _
  unfold effectPR
  simp only [chooseE,Equations.proj,match_model,oneE,incE,Equations.zero,p0,p1]
  rfl

theorem job_effect (x g h : M) :
    at2 effectPR (S h) (StockStackScore.work x g) = S (S h) := by
  rw [raw_effect,condS]
  simp [StockStackScore.work,StockStackScore.withTwo,StockWordFields.nth,StockWordFields.tailN,headCons]

/-- Actual stack word count, independent of word magnitudes/payload. -/
def depth (w : M) : M := StockBoundedFold.out (inc .zero) w

theorem depth_zero : depth (Z : M) = Z := by
  rw [depth,StockBoundedFold.out,StockBoundedFold.scan,runZ,sndPair]

theorem depth_cons (x w : M) : depth (consN x w) = S (depth w) := by
  unfold depth
  rw [StockBoundedFold.out_cons]
  have p : at1 (inc (.zero : PR 1)) x = O := by
    unfold at1
    rw [incE,Equations.zero]
    rfl
  rw [p,O,addSucc,addZero]

theorem positive_depth (w : M) (h : w ≠ Z) : depth w = S (depth (tail w)) := by
  conv => lhs; rw [← cons_eta w h]
  rw [depth_cons]

theorem depth_none (w : M) : depth w = Z ↔ w = Z := by
  constructor
  · intro e
    by_cases h : w = Z
    · exact h
    · rw [positive_depth w h] at e
      exact False.elim (Equations.nz _ e)
  · rintro rfl
    exact depth_zero

/-- If the actual result-roster is valid to one answer, the first
pending command cannot have a refused depth effect. -/
def SafeOne (w d : M) : Prop := roster w (S (depth d)) = S O

theorem start_safe (x g : M) : SafeOne (consN (StockStackScore.work x g) Z) Z := by
  unfold SafeOne
  rw [depth_zero,roster_cons,job_effect,roster_zero]
  rfl

theorem head_affords (w r d : M) (h : SafeOne (consN w r) d) :
    at2 effectPR (S (depth d)) w ≠ Z := by
  intro z
  unfold SafeOne at h
  rw [roster_cons,z,roster_error] at h
  exact Equations.nz _ h.symm

theorem finish_singleton (d : M) (h : SafeOne Z d) : d = consN (head d) Z := by
  unfold SafeOne at h
  rw [roster_zero] at h
  have e : depth d = O := Equations.inj _ _ h
  have nz : d ≠ Z := by
    intro j; rw [j,depth_zero] at e
    exact Equations.nz _ e.symm
  rw [positive_depth d nz] at e
  have tz := (depth_none _).mp (Equations.inj _ _ e)
  conv => lhs; rw [← cons_eta d nz]
  rw [tz]

#print axioms roster_error
#print axioms finish_singleton
end Aperture.PRA.StockStackEffect

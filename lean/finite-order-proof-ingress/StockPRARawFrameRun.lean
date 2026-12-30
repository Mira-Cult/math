import StockPRARawFrameAct

set_option autoImplicit false
set_option warningAsError true
namespace Aperture.PRA.StockRawFrameRun
open Bridge Code
open StockRawFrameGo (attach)
open StockRawFrameAct (tick_frame)
open StockRawAppend (app app_zero app_cons app_exact)
open StockStackEffect (SafeOne)
open StockStackShape (run_shape)
open StockStackTick (tick_freeze)
open StockSponsor.Number (tick fillPR)
variable {M : Type} [Ops M] [Model M]

/-- At absolute microstep zero or until and including the first own
freeze, the original whole machine is the same framed state. -/
def FreshThrough (s i : M) := i = Z ∨ F (run tick (P i) s) ≠ Z

theorem predecessor_alive (s i : M) (h : F (run tick i s) ≠ Z) :
    FreshThrough s i := by
  by_cases z : i = Z
  · exact .inl z
  · refine .inr (fun e => h ?_)
    rw [← pos z,runS,tick_freeze _ e]
    exact e

theorem run_frame (s w d n : M) (h : SafeOne (F s) (G s)) :
    FreshThrough s n → run tick n (attach s w d) = attach (run tick n s) w d := by
  refine Model.induction (fun i => FreshThrough s i →
    run tick i (attach s w d) = attach (run tick i s) w d) ?_ ?_ ?_ n
  · unfold FreshThrough attach F G run P
    simp only [← app_exact]
    unfold pairN
    pra_matrix
  · intro _
    rw [runZ,runZ]
  · intro i old fresh
    have rel : F (run tick i s) ≠ Z := by
      rcases fresh with z|v
      · exact False.elim (Equations.nz _ z)
      · rw [predS] at v
        exact v
    rw [runS,runS,old (predecessor_alive s i rel)]
    exact tick_frame _ _ _ rel (run_shape s i h)

/-- Clock for the first actual work-stack freeze: stop counting only
when the very same original isolated tick would freeze. -/
def countTick : PR 1 :=
  let s := one first (.proj 0)
  let i := one second (.proj 0)
  chooseZero (one first s) (.proj 0) (pair (one tick s) (inc i))

def meter (s n : M) := run countTick n (pairN s Z)

theorem count_eval (w : M) :
    at1 countTick w = cond (F (F w)) w (pairN (at1 tick (F w)) (S (G w))) := by
  unfold at1 countTick
  simp only [chooseE,oneE,Equations.proj,pairE,incE]
  rfl

theorem meter_eq (s n : M) :
    let m := meter s n
    F m = run tick n s ∧ F m = run tick (G m) s ∧ FreshThrough s (G m) ∧ G m ≤ₚ n := by
  refine Model.induction (fun i =>
    F (meter s i) = run tick i s ∧ F (meter s i) = run tick (G (meter s i)) s ∧
      FreshThrough s (G (meter s i)) ∧ G (meter s i) ≤ₚ i) ?_ ?_ ?_ n
  · unfold meter FreshThrough run F G P LEq
    pra_matrix
  · simp only [meter,runZ,fstPair,sndPair,FreshThrough,true_or,true_and]
    exact leZ _
  · intro i ih
    have ed := show meter s (S i) = _ from
      (runS countTick i (pairN s Z)).trans (count_eval (meter s i))
    rw [ed,runS]
    by_cases h : F (F (meter s i)) = Z
    · rw [h,condZ,← ih.1,tick_freeze _ h]
      exact ⟨rfl,ih.2.1,ih.2.2.1,leTrans ih.2.2.2 (leStep _)⟩
    · rw [condNZ h,fstPair,sndPair,ih.1,runS]
      refine ⟨rfl,?_,?_,leSucc ih.2.2.2⟩
      · rw [← ih.2.1,← ih.1]
      · refine .inr ?_
        rw [predS,← ih.2.1]
        exact h

theorem fill_framed (x g w d : M) (nz : x ≠ Z) :
    let s := StockFillFrozen.start x g
    let i := G (meter s (x ⊕ₚ x))
    i ≤ₚ x ⊕ₚ x ∧
      run tick i (attach s w d) = pairN w (consN (at2 fillPR x g) d) := by
  intro s i
  have e := meter_eq s (x ⊕ₚ x)
  refine ⟨e.2.2.2,?_⟩
  have b : SafeOne (F s) (G s) := by
    change SafeOne (F (pairN _ _)) (G (pairN _ _))
    rw [fstPair,sndPair]
    exact StockStackEffect.start_safe x g
  rw [run_frame _ _ _ _ b e.2.2.1]
  have same : run tick i s = run tick (x ⊕ₚ x) s := e.2.1.symm.trans e.1
  rw [same,StockStackShape.fill_singleton _ _ nz,attach,fstPair,sndPair,app_zero,app_cons,app_zero]

#print axioms run_frame
#print axioms meter_eq
#print axioms fill_framed
end Aperture.PRA.StockRawFrameRun

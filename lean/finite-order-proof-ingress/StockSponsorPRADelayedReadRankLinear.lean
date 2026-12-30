import StockSponsorPRAStaticMachine

/-! Smaller rank for the read-only fragment of the actual historical
relation scheduler. This rank has no descriptor-height traversal.
An upper ASK calls two MOVE jobs at the predecessor sort; MOVE calls
one ASK at the same sort. The historical (larger) ASK allowance suffices
at every model word. No change to the actual compiler or output. -/
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false
namespace StockSponsor.PRA.Delayed.ReadLinear
open Aperture.PRA
open Aperture.Bridge (PR)
open Aperture.Code (left right chooseZero add inc)
open StockSponsor.Static (period)
variable {M : Type} [Ops M] [Model M]

def rawAsk (s l a : M) := pairN Z (pairN s (pairN l a))
def rawMove (d s l v : M) := pairN O (pairN d (pairN s (pairN l v)))

def rankPR : PR 1 :=
  let w : PR 1 := .proj 0
  let a := left (right w)
  let b := left (right (right w))
  chooseZero (left w) (add a a) (inc (add b b))

theorem ask_rank (s l a : M) : at1 rankPR (rawAsk s l a) = s ⊕ₚ s := by
  let v := push (rawAsk s l a) Fin.elim0
  have h : v 0 = rawAsk s l a := rfl
  change eval rankPR v = _
  simp only [rankPR,chooseE,leftE,rightE,Equations.proj,h,rawAsk,fstPair,sndPair,
    condZ,addE]

theorem move_rank (d s l v : M) : at1 rankPR (rawMove d s l v) = S (s ⊕ₚ s) := by
  let x := push (rawMove d s l v) Fin.elim0
  have h : x 0 = rawMove d s l v := rfl
  change eval rankPR x = _
  simp only [rankPR,chooseE,leftE,rightE,Equations.proj,h,rawMove,fstPair,sndPair,
    condO,incE,addE]

theorem move_calls_ask (s l a d v : M) :
    at1 rankPR (rawAsk s l a) <ₚ at1 rankPR (rawMove d s l v) := by
  rw [ask_rank,move_rank]
  exact leR _

theorem ask_calls_move (s l a d v : M) :
    at1 rankPR (rawMove d s l v) <ₚ at1 rankPR (rawAsk (S s) l a) := by
  rw [move_rank,ask_rank,addS,addSucc]
  exact leR _

def scale (s : M) := S (at1 (period 3) s)
def askLimit (s d : M) := timesM (scale s) (timesM (lit 3) d ⊕ₚ lit 2)

private theorem one_times (a : M) : timesM O a = a := by
  change timesM (S Z) a = a
  rw [timesM_S_left,timesM_Z_left,addZ]

private theorem times_two (a : M) : timesM a (lit 2) = a ⊕ₚ a := by
  change timesM a (S (S Z)) = a ⊕ₚ a
  rw [timesM_S_right,timesM_S_right,timesM_Z_right,addZero]

theorem period_lower (s : M) : s ≤ₚ at1 (period 3) s := by
  refine Model.induction (fun i => i ≤ₚ at1 (period 3) i)
    (by unfold LEq; pra_matrix) ?_ ?_ s
  · rw [periodM_Z]; exact leR _
  · intro i ih
    rw [periodM_S]
    apply leSucc
    have h : (O : M) ≤ₚ lit 3 := leSucc (leZ (lit 2))
    have h' := timesM_mono_left h (S (at1 (period 3) i))
    rw [one_times] at h'
    exact leTrans ih (leTrans (leStep _) h')

theorem ask_budget (s l a : M) : at1 rankPR (rawAsk s l a) ≤ₚ askLimit s (F a) := by
  rw [ask_rank]
  have h : s ≤ₚ scale s := leTrans (period_lower s) (leStep _)
  have h' : scale s ⊕ₚ scale s ≤ₚ askLimit s (F a) := by
    rw [← times_two]
    exact timesM_mono_right _ (leParts' _ _)
  exact leTrans (add_le_add_M h h) h'

#print axioms ask_rank
#print axioms move_rank
#print axioms move_calls_ask
#print axioms ask_calls_move
#print axioms period_lower
#print axioms ask_budget
end StockSponsor.PRA.Delayed.ReadLinear

import StockPRAStackScore

set_option autoImplicit false
set_option warningAsError true
namespace Aperture.PRA.StockRawAppend
open Bridge Code
open StockWordFields (push_model tail_model head_model)
open StockPairRaw (cons_eta)
open StockIndexedUnifiedPRScaffold (valuePR lookupPR tailPR)
open StockIndexedUnifiedPRPaint (pushPR)
variable {M : Type} [Ops M] [Model M]

/-- Dynamic lookup in the exact packed field dialect. -/
theorem value_model {k : Nat} (i w : PR k) (a : Fin k → M) :
    eval (valuePR i w) a = head (run tailPR (eval i a) (eval w a)) := by
  unfold valuePR
  rw [oneE,twoE]
  change P (at2 lookupPR (eval i a) (eval w a)) = _
  unfold lookupPR at2
  rw [oneE,twoE,Equations.proj,Equations.proj]
  change P (at1 StockIndexedUnifiedPRScaffold.headPR (run tailPR (eval i a) (eval w a))) = _
  rw [head_model]

def evolve : PR 1 :=
  let i := one first (.proj 0)
  let old := one second (.proj 0)
  let w := inc i
  let a := hd w
  let t := tl w
  let row := pushPR a (valuePR (sub i t) old)
  pair w (pushPR row old)

def seed (z : M) : M := pairN Z (consN z Z)
def flow (z i : M) : M := run evolve i (seed z)
def table (z i : M) : M := G (flow z i)
def app (w z : M) : M := head (table z w)

def appPR : PR 2 :=
  let i := PR.proj 0
  let z := PR.proj 1
  let start := pair .zero (pushPR z .zero)
  hd (one second (two (iterate evolve) i start))

theorem app_exact (w z : M) : at2 appPR w z = app w z := by
  let a := push w (push z Fin.elim0)
  have h0 : a 0 = w := rfl
  have h1 : a 1 = z := rfl
  change eval appPR a = _
  unfold appPR app table flow seed
  simp only [headE,oneE,twoE,pairE,push_model,Equations.proj,Equations.zero,h0,h1]
  rfl

def rowAt (i w : M) := head (run tailPR i w)

theorem evolve_exact (s : M) :
    at1 evolve s = pairN (S (F s))
      (consN (consN (head (S (F s))) (rowAt (F s ⊖ₚ tail (S (F s))) (G s))) (G s)) := by
  unfold at1 evolve rowAt
  simp only [headE,tailE,oneE,value_model,incE,subE,pairE,push_model,Equations.proj]
  rfl

theorem position (z i : M) : F (flow z i) = i := by
  refine Model.induction (fun j => F (flow z j) = j) ?_ ?_ ?_ i
  · unfold flow run F
    pra_matrix
  · rw [flow,runZ,seed,fstPair]
  · intro j h
    unfold flow at h ⊢
    rw [runS,evolve_exact,fstPair,h]

theorem table_succ (z i : M) :
    table z (S i) = consN
      (consN (head (S i)) (rowAt (i ⊖ₚ tail (S i)) (table z i))) (table z i) := by
  unfold table
  rw [show flow z (S i) = at1 evolve (flow z i) from runS _ _ _,evolve_exact,sndPair,position]

theorem tail_commute (i w : M) :
    run tailPR (S i) w = run tailPR i (tail w) := by
  have e : O ⊕ₚ i = S i := by rw [O,addSucc,addZero]
  rw [← e,runPlus,O,runS,runZ,tail_model]

theorem tail_remove (i a w : M) :
    run tailPR (S i) (consN a w) = run tailPR i w := by
  rw [tail_commute,tailCons]

theorem earlier_table (z j d : M) :
    run tailPR d (table z (j ⊕ₚ d)) = table z j := by
  refine Model.induction (fun i => run tailPR i (table z (j ⊕ₚ i)) = table z j) ?_ ?_ ?_ d
  · unfold table flow G run
    pra_matrix
  · rw [addZ,runZ]
  · intro i h
    rw [addS,table_succ,tail_remove,h]

theorem lookup_earlier (z j i : M) (le : j ≤ₚ i) :
    rowAt (i ⊖ₚ j) (table z i) = app j z := by
  unfold rowAt app
  have h := earlier_table z j (i ⊖ₚ j)
  rw [invSub j i le] at h
  rw [h]

theorem app_zero (z : M) : app Z z = z := by
  rw [app,table,flow,runZ,seed,sndPair,headCons]

theorem app_cons (a w z : M) :
    app (consN a w) z = consN a (app w z) := by
  unfold app
  change head (table z (S (pairN a w))) = _
  rw [table_succ,headCons]
  change consN (head (consN a w)) (rowAt (pairN a w ⊖ₚ tail (consN a w)) (table z (pairN a w))) = _
  rw [headCons,tailCons,lookup_earlier z w (pairN a w) (sndSmall _ _)]
  rfl

#print axioms earlier_table
#print axioms app_cons
end Aperture.PRA.StockRawAppend

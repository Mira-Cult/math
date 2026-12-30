import OriginalSeedRecoder.Transport.ZeroSelect

/-!
A fixed binary structural recursion implemented by one explicit work stack.
This file proves the elementary transitions in every PRA model. The
parameter can change arbitrarily on each call; it is *not* bounded by
the rank of the original subtree.
-/
namespace Aperture.PRA.Finite
open Bridge Code
variable {M : Type} [Ops M] [Model M] {k : Nat}

def consP (x y : PR k) := inc (pair x y)
def leftP (x : PR k) := one first x
def rightP (x : PR k) := one second x

@[pra_eval] theorem consE (x y : PR k) (a : Fin k → M) :
    eval (consP x y) a = consN (eval x a) (eval y a) := by
  rw [consP,incE,pairE];rfl
@[pra_eval] theorem leftE (x : PR k) (a : Fin k → M) :
    eval (leftP x) a = F (eval x a) := oneE ..
@[pra_eval] theorem rightE (x : PR k) (a : Fin k → M) :
    eval (rightP x) a = G (eval x a) := oneE ..

/-- Combine receives the packed triple ⟨input,⟨leftResult,rightResult⟩⟩. -/
structure Binary where
  base : PR 1
  left : PR 1
  right : PR 1
  combine : PR 1

namespace Binary
variable (p : Binary)

def time : PR 1 :=
  .recN (constant 1) (inc (add (inc (.proj 0)) (.proj 0)))

def budget (n : M) := at1 time n

theorem budgetZ : budget (Z : M) = O := by
  unfold budget at1 time
  rw [Equations.recZ,constE]; rfl

theorem budgetS (n : M) : budget (S n) = S (S (budget n) ⊕ₚ budget n) := by
  unfold budget at1 time
  rw [Equations.recS,incE,addE,incE,Equations.proj]; rfl

def todo (n x k : M) := consN (pairN (S n) x) k
def done (x k : M) := consN (pairN Z x) k
def launch (n x k v : M) := pairN (todo n x k) v
def finish (k v a : M) := pairN k (consN a v)
def merge (x l r : M) := at1 p.combine (pairN x (pairN l r))

def todoP (n x k : PR 1) := consP (pair (inc n) x) k
def doneP (x k : PR 1) := consP (pair .zero x) k

def engine : PR 1 :=
  let w := leftP (.proj 0)
  let v := rightP (.proj 0)
  let k := tl w
  let d := leftP (hd w)
  let n := one pred d
  let m := one pred n
  let x := rightP (hd w)
  let r := hd v
  let l := hd (tl v)
  let out := one p.combine (pair x (pair l r))
  chooseZero d
    (pair k (consP out (tl (tl v))))
    (chooseZero n
      (pair k (consP (one p.base x) v))
      (pair (todoP m (one p.left x) (todoP m (one p.right x) (doneP x k))) v))

theorem launchZ (x k v : M) :
    at1 p.engine (launch Z x k v) = finish k v (at1 p.base x) := by
  unfold at1 engine launch todo finish
  simp only [pra_eval,push,Fin.cases_zero]; rfl

theorem launchS (n x k v : M) :
    at1 p.engine (launch (S n) x k v) =
      launch n (at1 p.left x) (todo n (at1 p.right x) (done x k)) v := by
  unfold at1 engine launch todo done
  simp only [pra_eval,push,Fin.cases_zero,todoP,doneP]; rfl

theorem finishE (x k v l r : M) :
    at1 p.engine (pairN (done x k) (consN r (consN l v))) =
      finish k v (p.merge x l r) := by
  unfold at1 engine finish done merge
  simp only [pra_eval,push,Fin.cases_zero]

def trace (n x k v : M) := run p.engine (budget n) (launch n x k v)
def value (n x : M) := head (G (p.trace n x Z Z))

theorem traceZ (x k v : M) : p.trace Z x k v = finish k v (at1 p.base x) := by
  rw [trace,budgetZ,O,runS,runZ,launchZ]

theorem traceS (n x k v : M)
    (l : p.trace n (at1 p.left x) (todo n (at1 p.right x) (done x k)) v =
      finish (todo n (at1 p.right x) (done x k)) v (p.value n (at1 p.left x)))
    (r : p.trace n (at1 p.right x) (done x k) (consN (p.value n (at1 p.left x)) v) =
      finish (done x k) (consN (p.value n (at1 p.left x)) v) (p.value n (at1 p.right x))) :
    p.trace (S n) x k v =
      finish k v (p.merge x (p.value n (at1 p.left x)) (p.value n (at1 p.right x))) := by
  rw [trace,budgetS,runS,runPlus,show S (budget n) = S Z ⊕ₚ budget n from by rw [addSucc,addZero],
    runPlus,runS,runZ,launchS]
  unfold trace at l r
  rw [l]
  change at1 _ (run _ _ (launch _ _ _ _)) = _
  rw [r]
  exact p.finishE ..

def traceP (n x k v : PR 1) : PR 1 :=
  two (iterate p.engine) (one time n) (pair (todoP n x k) v)

def valueP (n x : PR 1) : PR 1 := hd (rightP (p.traceP n x .zero .zero))

@[pra_eval] theorem traceE (n x k v : PR 1) (a : Fin 1 → M) :
    eval (p.traceP n x k v) a = p.trace (eval n a) (eval x a) (eval k a) (eval v a) := by
  simp only [traceP,todoP,pra_eval];rfl

@[pra_eval] theorem valueE (n x : PR 1) (a : Fin 1 → M) :
    eval (p.valueP n x) a = p.value (eval n a) (eval x a) := by
  simp only [valueP,pra_eval];rfl

/-- Four-field instance: remaining height, input, pending operations,
and accumulated outputs. -/
def args (n x k v : M) := pairN n (pairN x (pairN k v))
def argsP (n x k v : PR 1) := pair n (pair x (pair k v))

def n₀ := leftP (.proj 0 : PR 1)
def x₀ := leftP (rightP (.proj 0 : PR 1))
def k₀ := leftP (rightP (rightP (.proj 0 : PR 1)))
def v₀ := rightP (rightP (rightP (.proj 0 : PR 1)))

def check : PR 1 :=
  eqIf (p.traceP n₀ x₀ k₀ v₀)
    (pair k₀ (consP (p.valueP n₀ x₀) v₀)) (constant 1) .zero

theorem checkE (u : M) :
    at1 p.check u = O ↔
    p.trace (F u) (F (G u)) (F (G (G u))) (G (G (G u))) =
      finish (F (G (G u))) (G (G (G u))) (p.value (F u) (F (G u))) := by
  unfold at1 check
  by_cases e : p.trace (F u) (F (G u)) (F (G (G u))) (G (G (G u))) =
      finish (F (G (G u))) (G (G (G u))) (p.value (F u) (F (G u)))
  · rw [eqIfSame]
    · rw [constE,iff_true_intro e];exact iff_true_intro rfl
    · simp only [n₀,x₀,k₀,v₀,pra_eval,push,Fin.cases_zero]
      exact e
  · rw [eqIfDiff]
    · rw [Equations.zero,iff_false_intro e]
      exact iff_false_intro (fun h => Equations.nz _ h.symm)
    · simp only [n₀,x₀,k₀,v₀,pra_eval,push,Fin.cases_zero]
      exact e

def subcall (side empty : Bool) : PR 1 :=
  let n := one pred n₀
  let l := one p.left x₀
  let r := one p.right x₀
  let k : PR 1 := if empty then .zero else k₀
  let v : PR 1 := if empty then .zero else v₀
  if side then
    argsP n r (doneP x₀ k) (consP (p.valueP n l) v)
  else
    argsP n l (todoP n r (doneP x₀ k)) v

theorem subcallE (u : M) (side empty : Bool) :
    at1 (p.subcall side empty) u =
      let n := P (F u)
      let x := F (G u)
      let k := if empty then Z else F (G (G u))
      let v := if empty then Z else G (G (G u))
      let l := at1 p.left x
      let r := at1 p.right x
      if side then args n r (done x k) (consN (p.value n l) v)
      else args n l (todo n r (done x k)) v := by
  cases side <;> cases empty <;>
    simp only [at1,subcall,argsP,doneP,todoP,n₀,x₀,k₀,v₀,pra_eval,
      push,Fin.cases_zero,Bool.false_eq_true,ite_false,ite_true] <;> rfl

def calls := [p.subcall false false,p.subcall true false,
              p.subcall false true,p.subcall true true]

private theorem recur (u n : M) (e : F u = S n)
    (ih : ∀ f ∈ p.calls, at1 first (at1 f u) <ₚ at1 first u → at1 p.check (at1 f u) = O)
    (empty : Bool) :
    let x := F (G u)
    let k := if empty then Z else F (G (G u))
    let v := if empty then Z else G (G (G u))
    p.trace (S n) x k v =
      finish k v (p.merge x (p.value n (at1 p.left x)) (p.value n (at1 p.right x))) := by
  have child (side : Bool) := by
    have a := ih (p.subcall side empty) (by cases side <;> cases empty <;> simp [calls])
    have lt : at1 first (at1 (p.subcall side empty) u) <ₚ at1 first u := by
      rw [fE,fE,subcallE,e,predS]
      cases side <;> simp only [Bool.false_eq_true,ite_false,ite_true,args,fstPair] <;> exact leR _
    have b := (p.checkE _).mp (a lt)
    rw [subcallE,e,predS] at b
    exact b
  apply p.traceS
  · simpa only [Bool.false_eq_true,ite_false,args,fstPair,sndPair] using child false
  · simpa only [ite_true,args,fstPair,sndPair] using child true

theorem valueZ (x : M) : p.value Z x = at1 p.base x := by
  rw [value,traceZ,finish,sndPair,headCons]

theorem checkAll (u : M) : at1 p.check u = O := by
  apply treeInduction first p.check p.calls _ u
  intro w ih
  rw [checkE]
  rcases casesZS (F w) with e|⟨n,e⟩
  · rw [e,traceZ,valueZ]
  · have a := p.recur w n e ih false
    have b := p.recur w n e ih true
    simp only [Bool.false_eq_true,ite_true,ite_false] at a b
    rw [e,value,b,finish,finish,sndPair,headCons]
    exact a

theorem traceEq (n x k v : M) :
    p.trace n x k v = finish k v (p.value n x) := by
  have h := (p.checkE _).mp (p.checkAll (args n x k v))
  simpa only [args,fstPair,sndPair] using h

theorem valueS (n x : M) : p.value (S n) x =
    p.merge x (p.value n (at1 p.left x)) (p.value n (at1 p.right x)) := by
  rw [value,p.traceS _ _ _ _ (p.traceEq ..) (p.traceEq ..),finish,sndPair,headCons]

#print axioms valueZ
#print axioms valueS
end Binary
end Aperture.PRA.Finite

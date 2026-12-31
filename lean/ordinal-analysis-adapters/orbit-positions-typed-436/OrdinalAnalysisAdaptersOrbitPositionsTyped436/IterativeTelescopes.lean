import OrdinalAnalysisAdaptersOrbitPositionsTyped436.IterativeSubstitution
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1000000
namespace NativeLongAsk.IterativeCollapseTerms
open TypeConfluence

def lams : List Ty → Term → Term
  | [],b => b
  | a::as,b => .lam a (lams as b)
def liftEnv : Nat → (Nat → Term) → Nat → Term
  | 0,f => f
  | n+1,f => Term.upSub (liftEnv n f)

theorem liftEnvComm (n : Nat) (f : Nat → Term) : liftEnv n (Term.upSub f) = Term.upSub (liftEnv n f) := by
  induction n with
  | zero => rfl
  | succ n ih => simp [liftEnv,ih]

theorem lamsSub (as : List Ty) (b : Term) (f : Nat → Term) :
    (lams as b).sub f = lams as (b.sub (liftEnv as.length f)) := by
  induction as generalizing f with
  | nil => rfl
  | cons a as ih => simp [lams,Term.sub,ih,liftEnv,liftEnvComm]

def pop (x : Term) : Nat → Term
  | 0 => x
  | i+1 => .var i

theorem liftPop (k i : Nat) (x : Term) :
    liftEnv k (pop x) i = if i<k then .var i else if i=k then x.ren (·+k) else .var (i-1) := by
  induction k generalizing i with
  | zero => cases i <;> simp [liftEnv,pop]
            exact (termRen_id x).symm
  | succ k ih =>
    cases i with
    | zero => simp [liftEnv,Term.upSub]
    | succ i =>
      simp only [liftEnv,Term.upSub,ih]
      by_cases hi : i<k
      · simp [hi,Nat.succ_lt_succ_iff,Term.ren,show i+1≠k+1 by omega]
      · by_cases e : i=k
        · subst i; simp [termRen_comp,Nat.add_assoc]
        · simp [hi,e,Nat.succ_lt_succ_iff,Term.ren,show i-1+1=i by omega]

def env : List Term → Nat → Term
  | [],i => .var i
  | a::_,0 => a
  | _::xs,i+1 => env xs i

theorem envAbove (xs : List Term) (i : Nat) (h : xs.length ≤ i) : env xs i = .var (i-xs.length) := by
  induction xs generalizing i with
  | nil => simp [env]
  | cons a xs ih =>
    cases i with
    | zero => simp at h
    | succ i => simp [env,ih i (by simpa using h)]

theorem envAppendBelow (xs ys : List Term) (i : Nat) (h : i<xs.length) : env (xs++ys) i = env xs i := by
  induction xs generalizing i with
  | nil => simp at h
  | cons a xs ih =>
    cases i with
    | zero => rfl
    | succ i => exact ih i (by simpa using h)

theorem envAppendAbove (xs ys : List Term) (i : Nat) (h : xs.length≤i) : env (xs++ys) i = env ys (i-xs.length) := by
  induction xs generalizing i with
  | nil => simp [env]
  | cons a xs ih =>
    cases i with
    | zero => simp at h
    | succ i => simpa [env] using ih i (by simpa using h)

theorem aboveShift (xs : List Term) (x : Term) : (x.ren (·+xs.length)).sub (env xs) = x := by
  rw [termSubRen]
  have eq : (fun i => env xs (i+xs.length)) = Term.var := by
    funext i; rw [envAbove _ _ (by omega)]; simp
  rw [eq,termSubId]

theorem envExtend (xs : List Term) (x : Term) (i : Nat) :
    (liftEnv xs.length (pop x) i).sub (env xs) = env (xs++[x]) i := by
  rw [liftPop]
  by_cases hi : i<xs.length
  · simp only [hi,ite_true,envAppendBelow _ _ _ hi]; rfl
  · simp only [hi,ite_false,envAppendAbove xs [x] i (by omega)]
    by_cases he : i=xs.length
    · subst i; simp [env,aboveShift]
    · simp only [he,ite_false]
      change env xs (i-1) = env [x] (i-xs.length)
      rw [envAbove _ _ (by omega)]
      have h : i-xs.length = (i-1-xs.length)+1 := by omega
      rw [h]; rfl

/-- Exact beta reduction of a curried telescope with arbitrary open
arguments. The resulting environment contains the last argument first. -/
theorem telescopeBeta (as : List Ty) (xs : List Term) (b : Term) (h : as.length=xs.length) :
    Red (apps (lams as b) xs) (b.sub (env xs.reverse)) := by
  induction as generalizing xs b with
  | nil =>
    cases xs with
    | nil => simpa [apps,lams,env,termSubId] using (Multi.refl (R:=Step) b)
    | cons x xs => simp at h
  | cons a as ih =>
    cases xs with
    | nil => simp at h
    | cons x xs =>
      have e : as.length=xs.length := by simpa using h
      refine (Red.apps (beta a (lams as b) x) xs).trans ?_
      unfold Term.plug
      change Red (apps ((lams as b).sub (pop x)) xs) _
      rw [lamsSub]
      refine (ih xs _ e).trans ?_
      rw [termSubComp,List.reverse_cons]
      have eq : (fun i => (liftEnv as.length (pop x) i).sub (env xs.reverse)) = env (xs.reverse++[x]) := by
        funext i; rw [e,←List.length_reverse (as:=xs)]; exact envExtend _ _ _
      rw [eq]
      exact .refl _

#print axioms telescopeBeta
end NativeLongAsk.IterativeCollapseTerms

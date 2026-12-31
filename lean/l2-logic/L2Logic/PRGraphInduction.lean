import L2Logic.PRGraphFunctional
import L2Logic.PRGraphCongruence

/-! A reusable object-arithmetic induction rule for graph identities.
The ordinary PA-style proof can state its base and successor cases
using freshly recompiled graph syntax; canonical alpha normalization
constructs the one fixed induction formula and all substitution
obligations automatically. -/
set_option autoImplicit false
set_option warningAsError true
namespace L2Logic.ACA0.Context
open L2Logic.L2 PALogic.Spec.PA PALogic.PAControls PALogic.PRRepresentation Aperture.Bridge
variable {T : L2.Form→Prop}

theorem arithSubstitution (p : L2.Form) (x : Nat) (t : Term) (h : IsArith p) :
    IsArith (p.subst0 x t) := by
  induction p <;> simp_all [IsArith,L2.Form.subst0]
  split <;> simp_all [IsArith]

theorem arithAlpha (p : L2.Form) (n : Nat) (h : IsArith p) : IsArith (alphaNormalize p n) := by
  induction p generalizing n with
  | eq _ _=>trivial
  | lt _ _=>trivial
  | mem _ _=>trivial
  | imp p q ih jh=>exact ⟨ih n h.1,jh n h.2⟩
  | neg p ih=>exact ih n h
  | all1 X p ih=>exact False.elim h
  | all0 x p ih=>exact arithSubstitution _ _ _ (ih (n+1) h)

/-- Provability of the zero case and successor implication of a graph
identity yields every term instance. This uses actual ACA0 numeric
induction on a fixed, capture-safe normalized graph. -/
theorem graphInduction {m : Nat} (p : PR m) (ts : Fin m→Term) (out : Term) (x : Nat) (a : Term)
    (base : D T [] (graph p (fun i=>(ts i).subst x .zero) (out.subst x .zero)))
    (step : D T [] (.imp (graph p ts out)
        (graph p (fun i=>(ts i).subst x (.succ (.var x))) (out.subst x (.succ (.var x)))))) :
    D T [] (graph p (fun i=>(ts i).subst x a) (out.subst x a)) := by
  let P:=graph p ts out
  let Z:=graph p (fun i=>(ts i).subst x .zero) (out.subst x .zero)
  let S:=graph p (fun i=>(ts i).subst x (.succ (.var x))) (out.subst x (.succ (.var x)))
  let A:=graph p (fun i=>(ts i).subst x a) (out.subst x a)
  let used:=x::(a.vars++P.freeNumVars++boundNums P++Z.freeNumVars++boundNums Z++
    S.freeNumVars++boundNums S++A.freeNumVars++boundNums A)
  let n:=freshVar used
  have low (v : Nat) (h : v∈used) : v<n:=by
    unfold n freshVar; have :=le_maxVar h; omega
  have xn : x<n:=low x (by simp [used])
  have an : ∀ v∈a.vars,v<n:=fun v h=>low v (by simp [used,h])
  have hp : NamesBelow P n:=by intro v h; apply low; rcases List.mem_append.mp h with h|h <;> simp [used,h]
  have hz : NamesBelow Z n:=by intro v h; apply low; rcases List.mem_append.mp h with h|h <;> simp [used,h]
  have hs : NamesBelow S n:=by intro v h; apply low; rcases List.mem_append.mp h with h|h <;> simp [used,h]
  have ha : NamesBelow A n:=by intro v h; apply low; rcases List.mem_append.mp h with h|h <;> simp [used,h]
  let Q:=alphaNormalize P n
  have eqZ : Q.subst0 x .zero=alphaNormalize Z n:=graphNormRecompile p ts out x .zero n xn hp hz
  have eqS : Q.subst0 x (.succ (.var x))=alphaNormalize S n:=
    graphNormRecompile p ts out x (.succ (.var x)) n xn hp hs
  have eqA : Q.subst0 x a=alphaNormalize A n:=graphNormRecompile p ts out x a n xn hp ha
  obtain ⟨_,_,qToP⟩:=alphaSpec (T:=T) P n hp
  obtain ⟨_,zToQ,_⟩:=alphaSpec (T:=T) Z n hz
  obtain ⟨_,sToQ,_⟩:=alphaSpec (T:=T) S n hs
  obtain ⟨_,_,aFromQ⟩:=alphaSpec (T:=T) A n ha
  have b : D T [] (Q.subst0 x .zero):=by rw [eqZ]; exact mp zToQ base
  have next : D T [Q] (Q.subst0 x (.succ (.var x))) := by
    have old : D T [Q] P:=mp (weaken qToP (by simp)) (hyp (by simp [Q]))
    have new : D T [Q] S:=mp (weaken step (by simp)) old
    rw [eqS]
    exact mp (weaken sToQ (by simp)) new
  have arith : IsArith Q:=arithAlpha P n (L2Logic.CodedOmega.Arithmetic.ofPA_arith _)
  have all : D T [] (.all0 x Q) := induction arith
    (alphaSafeBelow P n x .zero (by simp [Term.vars]))
    (alphaSafeBelow P n x (.succ (.var x)) (by
      intro v hv
      have e : v=x:=by simpa [Term.vars] using hv
      exact e.symm ▸ xn))
    b next (by simp)
  have h:=all0Elim all a (alphaSafeBelow P n x a an)
  rw [eqA] at h
  exact mp aFromQ h

#print axioms graphInduction
end L2Logic.ACA0.Context

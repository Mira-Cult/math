import PRAL2Bridge.PRAFormulaAlpha

/-! Object arithmetic induction for relationally translated PRA formulas. -/
set_option autoImplicit false
set_option warningAsError true
namespace L2Logic.ACA0.Context
open L2Logic.L2 PALogic.Spec.PA PALogic.PAControls PALogic.PRRepresentation Aperture.Bridge
open Aperture.PRA.Object (Tm Fm leSup)
variable {T : L2.Form→Prop} {Γ : List L2.Form}

theorem termGraphArith (t : Tm) (ρ : Nat→Term) (out : Term) :
    IsArith (termGraph t ρ out) :=
  L2Logic.CodedOmega.Arithmetic.ofPA_arith _

theorem translateArith (p : Fm) (ρ : Nat→Term) : IsArith (translate ρ p) := by
  induction p with
  | bot=>trivial
  | eq t u=>exact ⟨termGraphArith t ρ _,termGraphArith u ρ _⟩
  | imp p q ih jh=>exact ⟨ih,jh⟩

theorem alphaEnvArith (p : L2.Form) (env : Nat→Term) (n : Nat) (h : IsArith p) :
    IsArith (alphaEnv env p n) := by
  induction p generalizing env n with
  | eq _ _=>trivial
  | lt _ _=>trivial
  | mem _ _=>trivial
  | imp p q ih jh=>exact ⟨ih env n h.1,jh env n h.2⟩
  | neg p ih=>exact ih env n h
  | all1 _ _=>exact False.elim h
  | all0 x p ih=>exact ih (updateEnv env x (.var n)) (n+1) h

theorem translateInduction (p : Fm) (ρ : Nat→Term) (x : Nat) (a : Term)
    (fresh : ∀ f∈Γ,x∉f.freeNumVars)
    (base : D T Γ (translate (fun i=>(ρ i).subst x .zero) p))
    (step : D T (Γ++[translate ρ p]) (translate (fun i=>(ρ i).subst x (.succ (.var x))) p)) :
    D T Γ (translate (fun i=>(ρ i).subst x a) p) := by
  let P:=translate ρ p
  let Z:=translate (fun i=>(ρ i).subst x .zero) p
  let S:=translate (fun i=>(ρ i).subst x (.succ (.var x))) p
  let A:=translate (fun i=>(ρ i).subst x a) p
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
  have eqZ : Q.subst0 x .zero=alphaNormalize Z n:=translateSubstNorm p ρ x .zero n xn hp hz
  have eqS : Q.subst0 x (.succ (.var x))=alphaNormalize S n:=translateSubstNorm p ρ x (.succ (.var x)) n xn hp hs
  have eqA : Q.subst0 x a=alphaNormalize A n:=translateSubstNorm p ρ x a n xn hp ha
  obtain ⟨_,_,qToP⟩:=alphaSpec (T:=T) P n hp
  obtain ⟨_,zToQ,_⟩:=alphaSpec (T:=T) Z n hz
  obtain ⟨_,sToQ,_⟩:=alphaSpec (T:=T) S n hs
  obtain ⟨_,_,aFromQ⟩:=alphaSpec (T:=T) A n ha
  have b : D T Γ (Q.subst0 x .zero):=by rw [eqZ]; exact mp (weaken zToQ (by simp)) base
  have next : D T (Γ++[Q]) (Q.subst0 x (.succ (.var x))) := by
    have old : D T (Γ++[Q]) P:=mp (weaken qToP (by simp)) (hyp (by simp [Q]))
    have new : D T (Γ++[Q]) S:=mp (weaken (introImp step) (fun f h=>List.mem_append_left _ h)) old
    rw [eqS]
    exact mp (weaken sToQ (by simp)) new
  have arith : IsArith Q:=by
    unfold Q
    rw [← alphaEnvIdentity _ _ hp]
    exact alphaEnvArith P Term.var n (translateArith p ρ)
  have all : D T Γ (.all0 x Q) := induction arith
    (alphaSafeBelow P n x .zero (by simp [Term.vars]))
    (alphaSafeBelow P n x (.succ (.var x)) (by
      intro v hv
      have e : v=x:=by simpa [Term.vars] using hv
      exact e.symm ▸ xn))
    b next fresh
  have h:=all0Elim all a (alphaSafeBelow P n x a an)
  rw [eqA] at h
  exact mp (weaken aFromQ (by simp)) h

#print axioms translateInduction
end L2Logic.ACA0.Context

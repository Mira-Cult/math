import PRAL2Bridge.PRAFormulaGraph

/-! Canonical numeric alpha-normalization of the relational interpretation.
Only the effective free variables of the PRA formula affect the result. -/
set_option autoImplicit false
set_option warningAsError true
namespace L2Logic.ACA0.Context
open L2Logic.L2 PALogic.Spec.PA PALogic.PAControls PALogic.PRRepresentation Aperture.Bridge
open Aperture.PRA.Object (Tm Fm leSup)

theorem termGraphAlpha (t : Tm) (ρ ν e e' : Nat→Term) (a b : Term) (n : Nat)
    (h : ∀ i<t.bound,renameTerm e (ρ i)=renameTerm e' (ν i))
    (ho : renameTerm e a=renameTerm e' b) :
    alphaEnv e (termGraph t ρ a) n=alphaEnv e' (termGraph t ν b) n :=
  compileAlpha (termProgram t.bound t) (fun i=>ρ i.val) (fun i=>ν i.val) a b e e' n
    (fun i=>h i.val i.isLt) ho

theorem termRenameUpdate (e : Nat→Term) (a : Term) (x : Nat) (v : Term)
    (h : x∉a.vars) : renameTerm (updateEnv e x v) a=renameTerm e a := by
  apply renameTermCongr
  intro j hj
  have ne : j≠x:=fun eq=>h (eq ▸ hj)
  simp [updateEnv,ne]

theorem translateAlpha (p : Fm) (ρ ν e e' : Nat→Term) (n : Nat)
    (h : ∀ i<p.bound,renameTerm e (ρ i)=renameTerm e' (ν i)) :
    alphaEnv e (translate ρ p) n=alphaEnv e' (translate ν p) n := by
  induction p with
  | bot => rfl
  | eq t u =>
    let x:=eqWitness t u ρ
    let y:=eqWitness t u ν
    let e1:=updateEnv e x (.var n)
    let e2:=updateEnv e' y (.var n)
    have ht (i : Nat) (hi : i<t.bound) : renameTerm e1 (ρ i)=renameTerm e2 (ν i) := by
      rw [termRenameUpdate _ _ _ _ (termNames_fresh t ρ x (eqWitness_fresh t u ρ).1 ⟨i,hi⟩),
        termRenameUpdate _ _ _ _ (termNames_fresh t ν y (eqWitness_fresh t u ν).1 ⟨i,hi⟩)]
      exact h i (Nat.lt_of_lt_of_le hi (Nat.le_max_left _ _))
    have hu (i : Nat) (hi : i<u.bound) : renameTerm e1 (ρ i)=renameTerm e2 (ν i) := by
      rw [termRenameUpdate _ _ _ _ (termNames_fresh u ρ x (eqWitness_fresh t u ρ).2 ⟨i,hi⟩),
        termRenameUpdate _ _ _ _ (termNames_fresh u ν y (eqWitness_fresh t u ν).2 ⟨i,hi⟩)]
      exact h i (Nat.lt_of_lt_of_le hi (Nat.le_max_right _ _))
    have out : renameTerm e1 (.var x)=renameTerm e2 (.var y) := by simp [e1,e2,renameTerm,updateEnv]
    have l:=termGraphAlpha t ρ ν e1 e2 (.var x) (.var y) (n+1) ht out
    have r:=termGraphAlpha u ρ ν e1 e2 (.var x) (.var y) (n+1) hu out
    simp only [translate,L2.Form.ex0,eqBody,alphaEnv,L2.Form.and]
    change _ = _
    simp only [show updateEnv e (eqWitness t u ρ) (.var n)=e1 from rfl,
      show updateEnv e' (eqWitness t u ν) (.var n)=e2 from rfl]
    rw [l,r]
  | imp p q ih jh =>
    simp only [translate,alphaEnv]
    rw [ih (fun i hi=>h i (Nat.lt_of_lt_of_le hi (Nat.le_max_left _ _))),
      jh (fun i hi=>h i (Nat.lt_of_lt_of_le hi (Nat.le_max_right _ _)))]

theorem translateSubstNorm (p : Fm) (ρ : Nat→Term) (x : Nat) (a : Term) (n : Nat)
    (xn : x<n) (hp : NamesBelow (translate ρ p) n)
    (hq : NamesBelow (translate (fun i=>(ρ i).subst x a) p) n) :
    (alphaNormalize (translate ρ p) n).subst0 x a =
      alphaNormalize (translate (fun i=>(ρ i).subst x a) p) n := by
  rw [← alphaEnvIdentity _ _ hp,← alphaEnvIdentity _ _ hq,← alphaEnvSubst Term.var _ n x a xn]
  apply translateAlpha
  intro i _
  simp [renameTermSubst,renameTermId]

theorem termGraphEnv (t : Tm) (ρ ν : Nat→Term) (h : ∀ i<t.bound,ρ i=ν i) (out : Term) :
    termGraph t ρ out=termGraph t ν out := by
  unfold termGraph termGraphAt
  rw [show (fun i : Fin t.bound=>ρ i.val)=(fun i : Fin t.bound=>ν i.val) from funext (fun i=>h i.val i.isLt)]

theorem translateEnv (p : Fm) (ρ ν : Nat→Term) (h : ∀ i<p.bound,ρ i=ν i) :
    translate ρ p=translate ν p := by
  induction p with
  | bot=>rfl
  | imp p q ih jh=>
    simp [translate,ih (fun i hi=>h i (Nat.lt_of_lt_of_le hi (Nat.le_max_left _ _))),
      jh (fun i hi=>h i (Nat.lt_of_lt_of_le hi (Nat.le_max_right _ _)))]
  | eq t u=>
    have ht (i : Nat) (hi : i<t.bound) := h i (Nat.lt_of_lt_of_le hi (Nat.le_max_left _ _))
    have hu (i : Nat) (hi : i<u.bound) := h i (Nat.lt_of_lt_of_le hi (Nat.le_max_right _ _))
    have e1 : termNames t ρ=termNames t ν := by
      unfold termNames
      rw [show (fun i : Fin t.bound=>ρ i.val)=(fun i : Fin t.bound=>ν i.val) from funext (fun i=>ht i.val i.isLt)]
    have e2 : termNames u ρ=termNames u ν := by
      unfold termNames
      rw [show (fun i : Fin u.bound=>ρ i.val)=(fun i : Fin u.bound=>ν i.val) from funext (fun i=>hu i.val i.isLt)]
    have e : eqWitness t u ρ=eqWitness t u ν:=by simp [eqWitness,e1,e2]
    simp only [translate,e,eqBody,termGraphEnv t ρ ν ht,termGraphEnv u ρ ν hu]

#print axioms translateSubstNorm
#print axioms translateEnv
#print axioms translateAlpha
end L2Logic.ACA0.Context

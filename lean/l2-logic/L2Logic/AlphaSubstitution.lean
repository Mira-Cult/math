import L2Logic.AlphaNormalize

/-! Numeric alpha-normalization commutes with genuinely capture-safe
substitution below its fresh binder floor. The proof is syntactic;
the alpha-normalization implications themselves are object derivations. -/
set_option autoImplicit false
set_option warningAsError true
namespace L2Logic.ACA0.Context
open L2Logic.L2 PALogic.Spec.PA PALogic.PAControls LogicCommon.Hilbert

theorem termSubstCommute (a : Term) (x z : Nat) (s t : Term) (xz : x≠z)
    (xs : x∉s.vars) (zt : z∉t.vars) :
    (a.subst z s).subst x t=(a.subst x t).subst z s := by
  induction a with
  | var v =>
    by_cases vz : v=z
    · subst v; simp [Term.subst,Ne.symm xz,term_subst_of_not_mem _ _ _ xs]
    · by_cases vx : v=x
      · subst v; simp [Term.subst,xz,term_subst_of_not_mem _ _ _ zt]
      · simp [Term.subst,vz,vx]
  | zero=>rfl
  | succ a ih=>simp [Term.subst,ih]
  | add a b ih jh=>simp [Term.subst,ih,jh]
  | mul a b ih jh=>simp [Term.subst,ih,jh]

theorem formSubstCommute (p : L2.Form) (x z : Nat) (s t : Term) (xz : x≠z)
    (xs : x∉s.vars) (zt : z∉t.vars) :
    (p.subst0 z s).subst0 x t=(p.subst0 x t).subst0 z s := by
  induction p with
  | eq a b=>simp [L2.Form.subst0,termSubstCommute _ _ _ _ _ xz xs zt]
  | lt a b=>simp [L2.Form.subst0,termSubstCommute _ _ _ _ _ xz xs zt]
  | mem a X=>simp [L2.Form.subst0,termSubstCommute _ _ _ _ _ xz xs zt]
  | imp a b ih jh=>simp [L2.Form.subst0,ih,jh]
  | neg a ih=>simp [L2.Form.subst0,ih]
  | all1 X a ih=>simp [L2.Form.subst0,ih]
  | all0 y a ih=>
    by_cases e : y=x
    · subst y; simp [L2.Form.subst0,xz]
    · by_cases f : y=z
      · subst y; simp [L2.Form.subst0,Ne.symm xz]
      · simp [L2.Form.subst0,e,f,ih]

theorem namesBelowPart {p : L2.Form} {n : Nat} (h : NamesBelow p n) :
    (∀ x∈p.freeNumVars,x<n) ∧ (∀ x∈boundNums p,x<n) :=
  ⟨fun x hx=>h x (List.mem_append_left _ hx),fun x hx=>h x (List.mem_append_right _ hx)⟩

theorem namesBelowAllBody {p : L2.Form} {n z : Nat} (fresh : NamesBelow (.all0 z p) n) :
    NamesBelow p n := by
  have hz : z<n:=fresh z (by simp [boundNums])
  intro v hv
  by_cases e : v=z
  · simpa [e] using hz
  · apply fresh
    rcases List.mem_append.mp hv with h|h
    · simp [L2.Form.freeNumVars,h,e]
    · simp [boundNums,h]

theorem namesBelowImpLeft {p q : L2.Form} {n : Nat} (h : NamesBelow (.imp p q) n) :
    NamesBelow p n := by
  intro x hx
  apply h
  rcases List.mem_append.mp hx with e|e
  · simp [L2.Form.freeNumVars,e]
  · simp [boundNums,e]

theorem namesBelowImpRight {p q : L2.Form} {n : Nat} (h : NamesBelow (.imp p q) n) :
    NamesBelow q n := by
  intro x hx
  apply h
  rcases List.mem_append.mp hx with e|e
  · simp [L2.Form.freeNumVars,e]
  · simp [boundNums,e]

theorem alphaCommute (p : L2.Form) (n x : Nat) (t : Term) (xn : x<n)
    (tn : ∀ z∈t.vars,z<n) (fresh : NamesBelow p n) (safe : SafeSubst0 x t p) :
    alphaNormalize (p.subst0 x t) n=(alphaNormalize p n).subst0 x t := by
  induction p generalizing n with
  | eq a b=>rfl
  | lt a b=>rfl
  | mem a X=>rfl
  | imp p q ih jh =>
    simp only [SafeSubst0] at safe
    simp [L2.Form.subst0,alphaNormalize,ih n xn tn (namesBelowImpLeft fresh) safe.1,
      jh n xn tn (namesBelowImpRight fresh) safe.2]
  | neg p ih =>
    simp only [L2.Form.subst0,alphaNormalize]
    exact congrArg L2.Form.neg (ih n xn tn fresh safe)
  | all1 X p ih =>
    simp only [L2.Form.subst0,alphaNormalize]
    exact congrArg (L2.Form.all1 X) (ih n xn tn fresh safe)
  | all0 z p ih =>
    have zn : z<n:=fresh z (by simp [boundNums])
    have hp : NamesBelow p n:=namesBelowAllBody fresh
    by_cases e : z=x
    · subst z
      have h := alphaSpec (T:=fun _=>False) (.all0 x p) n fresh
      have xf : x∉(alphaNormalize (.all0 x p) n).freeNumVars := by
        intro h'
        have :=(h.1 x).mp h'
        simp [L2.Form.freeNumVars] at this
      rw [substNumFresh _ _ _ xf]
      simp [L2.Form.subst0]
    · have zt : z∉t.vars:=by
        rcases safe with eq|h
        · exact False.elim (e eq)
        · exact h.1
      have sp : SafeSubst0 x t p:=by
        rcases safe with eq|h
        · exact False.elim (e eq)
        · exact h.2
      have h := ih (n+1) (Nat.lt_succ_of_lt xn) (fun v hv=>Nat.lt_succ_of_lt (tn v hv))
        (fun v hv=>Nat.lt_succ_of_lt (hp v hv)) sp
      simp only [L2.Form.subst0,ite_eq_right e,alphaNormalize,ite_eq_right (Nat.ne_of_gt xn)]
      rw [h,formSubstCommute _ x z (.var n) t (Ne.symm e) (by simp [Term.vars,Nat.ne_of_lt xn]) zt]

#print axioms alphaCommute
end L2Logic.ACA0.Context

import L2Logic.ArithmeticModWitness

/-! Pairwise inverse formula for the actual moduli selected by a
common-multiple witness. -/
set_option autoImplicit false
set_option warningAsError true
namespace L2Logic.ACA0.Context
open L2Logic.L2 PALogic.Spec.PA PALogic.PAControls LogicCommon.Hilbert
variable {T : L2.Form→Prop} {Γ : List L2.Form}
local infixl:65 " +ₜ " => Term.add
local infixl:70 " *ₜ " => Term.mul

theorem withDifferenceAvoid {t u : Term} {goal : L2.Form} (h : D T Γ (.lt t u))
    (avoid : List Nat)
    (branch : ∀ d : Nat, d∉avoid → D T (Γ++[.eq u (.add t (.succ (.var d)))]) goal) : D T Γ goal := by
  let avoid' := Γ.flatMap L2.Form.freeNumVars ++ goal.freeNumVars ++ avoid
  obtain ⟨d,_,_,hd,p⟩:=ltWitnessAvoid (T:=T) t u avoid'
  have existsD : D T Γ (difference d t u):=mp (lift p) h
  apply ex0Elim existsD (branch d (fun hm=>hd (by simp [avoid',hm])))
  · intro f hf hm
    have hv : d∈Γ.flatMap L2.Form.freeNumVars:=List.mem_flatMap.mpr ⟨f,hf,hm⟩
    exact hd (by simp [avoid',hv])
  · intro hm; exact hd (by simp [avoid',hm])

def allMultiples (j k : Nat) (N C : Term) : L2.Form :=
  .all0 j (.imp (.lt .zero (.var j)) (.imp (.lt (.var j) (.succ N)) (divides k (.var j) C)))

theorem multipleAt {j k : Nat} {N C d : Term} (jk : j≠k) (hjN : j∉N.vars) (hjC : j∉C.vars)
    (hkd : k∉d.vars) (h : D T Γ (allMultiples j k N C))
    (pos : D T Γ (.lt .zero d)) (lt : D T Γ (.lt d (.succ N))) : D T Γ (divides k d C) := by
  let p:=L2.Form.imp (.lt .zero (.var j)) (.imp (.lt (.var j) (.succ N)) (divides k (.var j) C))
  have eq : p.subst0 j d=.imp (.lt .zero d) (.imp (.lt d (.succ N)) (divides k d C)) := by
    simp [p,divides,L2.Form.ex0,L2.Form.subst0,Term.subst,term_subst_of_not_mem N j d hjN,
      term_subst_of_not_mem C j d hjC,Ne.symm jk]
  have hi : D T Γ (p.subst0 j d) := all0Elim h d
    (by simp [divides,L2.Form.ex0,SafeSubst0,hkd])
  rw [eq] at hi
  exact mp (mp hi pos) lt

/-- All arithmetic and witness-renaming hypotheses are explicit. The
only number-theoretic input is the actual common-multiple formula. -/
theorem inverseFromMultiples {j k x u v : Nat} {a b N C : Term}
    (jk : j≠k) (xu : x≠u) (xv : x≠v) (uv : u≠v)
    (hjN : j∉N.vars) (hjC : j∉C.vars)
    (hk : k∉a.vars ∧ k∉b.vars ∧ k∉C.vars)
    (hx : x∉a.vars ∧ x∉b.vars ∧ x∉C.vars)
    (hu : u∉a.vars ∧ u∉b.vars ∧ u∉C.vars ∧ u≠k)
    (hv : v∉a.vars ∧ v∉b.vars ∧ v∉C.vars ∧ v≠k)
    (fk : ∀ f∈Γ,k∉f.freeNumVars)
    (hcommon : D T Γ (allMultiples j k N C))
    (gap : D T Γ (.lt a b)) (bd : D T Γ (.lt b (.succ N))) :
    D T Γ (inverseFormula x u v (modulus b C) (modulus a C)) := by
  let goal:=inverseFormula x u v (modulus b C) (modulus a C)
  apply withDifferenceAvoid gap [j,k,x,u,v]
  intro d fd
  have dk : d≠k:=by intro e; exact fd (by simp [e])
  have du : d≠u:=by intro e; exact fd (by simp [e])
  have dv : d≠v:=by intro e; exact fd (by simp [e])
  let D0:=Term.succ (.var d)
  let E:=L2.Form.eq b (.add a D0)
  let Δ:=Γ++[E]
  have diff : D T Δ E:=hyp (by simp [Δ])
  have bd' : D T Δ (.lt b (.succ N)):=weaken bd (fun f hf=>List.mem_append_left _ hf)
  have dlt : D T Δ (.lt D0 (.succ N)) :=
    ltAddElimRight (mp (ltRwLeft (.succ N) diff) bd')
  have dpos : D T Δ (.lt .zero D0) := liftPA (zero_lt_succ (.var d))
  have common : D T Δ (allMultiples j k N C) := weaken hcommon (fun f hf=>List.mem_append_left _ hf)
  have div : D T Δ (divides k D0 C) :=
    multipleAt jk hjN hjC (by simp [D0,Term.vars,Ne.symm dk]) common dpos dlt
  apply ex0Elim div
  · let F:=L2.Form.eq C (.mul D0 (.var k))
    let Δ':=Δ++[F]
    have h : D T Δ' F:=hyp (by simp [Δ'])
    have diff' := weaken (Δ:=Δ') diff (fun f hf=>List.mem_append_left _ hf)
    let p := pairwiseInverse diff' h
    exact inverseIntro p xu xv uv
      (by simp [modulus,Term.num,Term.vars,hx.1,hx.2.1,hx.2.2])
      (by simp [modulus,inverseTerm,Term.num,Term.vars,hu.1,hu.2.1,hu.2.2.1,hu.2.2.2])
      (by simp [modulus,inverseTerm,Term.num,Term.vars,hv.1,hv.2.1,hv.2.2.1,hv.2.2.2])
      (by simp [p,pairwiseInverse,Term.vars,hv.1,hv.2.2.2])
  · intro f hf
    rcases List.mem_append.mp hf with h|h
    · exact fk _ h
    · have e : f=E:=by simpa using h
      subst f
      simp [E,D0,L2.Form.freeNumVars,Term.vars,hk.1,hk.2.1,Ne.symm dk]
  · simp [inverseFormula,congFormula,modulus,L2.Form.ex0,L2.Form.freeNumVars,Term.vars,
      Term.num,hk.1,hk.2.1,hk.2.2]

#print axioms inverseFromMultiples
end L2Logic.ACA0.Context

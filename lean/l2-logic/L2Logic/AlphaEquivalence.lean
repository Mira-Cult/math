import L2Logic.AlphaSubstitution

/-! Full literal alpha-equivalence under numeric binder shadowing.
A common canonical normal form is a checkable proof-transport
certificate. Fresh existential elimination no longer needs the old
nonshadowing restriction on the original binder. -/
set_option autoImplicit false
set_option warningAsError true
namespace L2Logic.ACA0.Context
open L2Logic.L2 PALogic.Spec.PA PALogic.PAControls LogicCommon.Hilbert
variable {T : L2.Form→Prop} {Γ : List L2.Form}

theorem alphaTransport {p q : L2.Form} {n : Nat} (hp : NamesBelow p n) (hq : NamesBelow q n)
    (eq : alphaNormalize p n=alphaNormalize q n) (d : D T Γ p) :
    D T Γ q := by
  obtain ⟨_,hl,_⟩:=alphaSpec (T:=T) p n hp
  obtain ⟨_,_,hr⟩:=alphaSpec (T:=T) q n hq
  have h := mp (weaken hl (by simp)) d
  rw [eq] at h
  exact mp (weaken hr (by simp)) h

theorem termSubstChain (a : Term) (x y : Nat) (t : Term)
    (_xy : x≠y) (fy : y∉a.vars) :
    (a.subst x (.var y)).subst y t=a.subst x t := by
  induction a with
  | var z =>
    by_cases e : z=x
    · subst z; simp [Term.subst]
    · have zy : z≠y:=by simpa [Term.vars,eq_comm] using fy
      simp [Term.subst,e,zy]
  | zero=>rfl
  | succ a ih=>simp [Term.subst,ih fy]
  | add a b ih jh=>
    simp only [Term.vars,List.mem_append,not_or] at fy
    simp [Term.subst,ih fy.1,jh fy.2]
  | mul a b ih jh=>
    simp only [Term.vars,List.mem_append,not_or] at fy
    simp [Term.subst,ih fy.1,jh fy.2]

theorem formSubstChain (p : L2.Form) (x y : Nat) (t : Term)
    (xy : x≠y) (fy : y∉p.freeNumVars) (nbx : x∉boundNums p) (nby : y∉boundNums p) :
    (p.subst0 x (.var y)).subst0 y t=p.subst0 x t := by
  induction p with
  | eq a b =>
    simp only [L2.Form.freeNumVars,List.mem_append,not_or] at fy
    simp [L2.Form.subst0,termSubstChain _ _ _ _ xy fy.1,termSubstChain _ _ _ _ xy fy.2]
  | lt a b => 
    simp only [L2.Form.freeNumVars,List.mem_append,not_or] at fy
    simp [L2.Form.subst0,termSubstChain _ _ _ _ xy fy.1,termSubstChain _ _ _ _ xy fy.2]
  | mem a X=>simp [L2.Form.subst0,termSubstChain _ _ _ _ xy fy]
  | imp p q ih jh=>
    simp only [L2.Form.freeNumVars,List.mem_append,not_or] at fy
    simp only [boundNums,List.mem_append,not_or] at nbx nby
    simp [L2.Form.subst0,ih fy.1 nbx.1 nby.1,jh fy.2 nbx.2 nby.2]
  | neg p ih=>exact congrArg L2.Form.neg (ih fy nbx nby)
  | all1 X p ih=>exact congrArg (L2.Form.all1 X) (ih fy nbx nby)
  | all0 z p ih =>
    simp only [boundNums,List.mem_cons,not_or] at nbx nby
    have fp : y∉p.freeNumVars := by
      intro h; exact fy (by simp [L2.Form.freeNumVars,h,nby.1])
    simp [L2.Form.subst0,Ne.symm nbx.1,Ne.symm nby.1,ih fp nbx.2 nby.2]

theorem namesBelowReplace (p : L2.Form) (x y n : Nat) (hp : NamesBelow p n) (yn : y<n)
    (yfresh : y∉boundNums p) : NamesBelow (p.subst0 x (.var y)) n := by
  intro z hz
  rcases List.mem_append.mp hz with h|h
  · rcases (freeReplace p x y z yfresh).mp h with ⟨h,_⟩|⟨_,e⟩
    · exact hp z (List.mem_append_left _ h)
    · simpa [e] using yn
  · rw [boundNums_subst] at h
    exact hp z (List.mem_append_right _ h)

theorem alphaRenameNorm (p : L2.Form) (x y n : Nat) (xy : x≠y)
    (xn : x<n) (yn : y<n) (hp : NamesBelow p n) (yf : y∉p.freeNumVars) (yb : y∉boundNums p) :
    alphaNormalize (.all0 x p) n=alphaNormalize (.all0 y (p.subst0 x (.var y))) n := by
  simp only [alphaNormalize]
  rw [alphaCommute p (n+1) x (.var y) (Nat.lt_succ_of_lt xn)
    (by simp [Term.vars,Nat.lt_succ_of_lt yn]) (fun v h=>Nat.lt_succ_of_lt (hp v h))
    (safeVarOfNoBind x y p yb)]
  let q:=alphaNormalize p (n+1)
  have qx : x∉boundNums q:=by intro h; have :=alphaBound p (n+1) x h; omega
  have qy : y∉boundNums q:=by intro h; have :=alphaBound p (n+1) y h; omega
  have h := alphaSpec (T:=fun _=>False) p (n+1) (fun v h=>Nat.lt_succ_of_lt (hp v h))
  have qf : y∉q.freeNumVars:=fun h'=>yf ((h.1 y).mp h')
  rw [formSubstChain q x y (.var n) xy qf qx qy]

theorem all0RenameShadow {x y : Nat} {p : L2.Form} (xy : x≠y) (yf : y∉p.freeNumVars)
    (yb : y∉boundNums p) : D T [] (.imp (.all0 x p) (.all0 y (p.subst0 x (.var y)))) ∧
    D T [] (.imp (.all0 y (p.subst0 x (.var y))) (.all0 x p)) := by
  let used:=x::y::(p.freeNumVars++boundNums p)
  let n:=freshVar used
  have f (v : Nat) (h : v∈used) : v<n := by
    unfold n freshVar
    have :=le_maxVar h
    omega
  have xn : x<n:=f x (by simp [used])
  have yn : y<n:=f y (by simp [used])
  have hp : NamesBelow p n:=fun v h=>f v (by simp [used,h])
  have hq := namesBelowReplace p x y n hp yn yb
  have hx' : NamesBelow (.all0 x p) n := by
    intro v h
    rcases List.mem_append.mp h with h|h
    · exact hp v (List.mem_append_left _ (List.mem_filter.mp h).1)
    · rcases List.mem_cons.mp h with rfl|h
      · exact xn
      · exact hp v (List.mem_append_right _ h)
  have hy' : NamesBelow (.all0 y (p.subst0 x (.var y))) n := by
    intro v h
    rcases List.mem_append.mp h with h|h
    · exact hq v (List.mem_append_left _ (List.mem_filter.mp h).1)
    · rcases List.mem_cons.mp h with rfl|h
      · exact yn
      · exact hq v (List.mem_append_right _ h)
  have eq := alphaRenameNorm p x y n xy xn yn hp yf yb
  constructor
  · apply introImp
    exact alphaTransport hx' hy' eq (hyp (by simp))
  · apply introImp
    exact alphaTransport hy' hx' eq.symm (hyp (by simp))

theorem ex0RenameShadow {x y : Nat} {p : L2.Form} (xy : x≠y) (yf : y∉p.freeNumVars)
    (yb : y∉boundNums p) (d : D T Γ (.ex0 x p)) :
    D T Γ (.ex0 y (p.subst0 x (.var y))) := by
  have h := all0RenameShadow (T:=T) (p:=.neg p) xy yf yb
  exact mp ((under T Γ).contrapos (weaken h.2 (by simp))) d

theorem withExistsFreshShadow {x : Nat} {p goal : L2.Form} (d : D T Γ (.ex0 x p))
    (avoid : List Nat)
    (branch : ∀ y, x≠y → y∉avoid → y∉p.freeNumVars → y∉boundNums p →
      D T (Γ++[p.subst0 x (.var y)]) goal) : D T Γ goal := by
  let vs:=x::(avoid++p.freeNumVars++boundNums p++Γ.flatMap L2.Form.freeNumVars++goal.freeNumVars)
  let y:=freshVar vs
  have h : y∉vs:=freshVar_not_mem vs
  have xy : x≠y:=by intro e; exact h (by simp [vs,e])
  have favoid : y∉avoid:=fun e=>h (by simp [vs,e])
  have fp : y∉p.freeNumVars:=fun e=>h (by simp [vs,e])
  have fb : y∉boundNums p:=fun e=>h (by simp [vs,e])
  have d' := ex0RenameShadow xy fp fb d
  apply ex0Elim d' (branch y xy favoid fp fb)
  · intro f hf hm
    have e : y∈Γ.flatMap L2.Form.freeNumVars:=List.mem_flatMap.mpr ⟨f,hf,hm⟩
    exact h (by simp [vs,e])
  · intro hm; exact h (by simp [vs,hm])

#print axioms alphaTransport
#print axioms withExistsFreshShadow
end L2Logic.ACA0.Context

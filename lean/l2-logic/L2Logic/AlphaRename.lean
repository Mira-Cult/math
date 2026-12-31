import L2Logic.ACA0Context

/-! Reusable fresh numeric binder renaming for the existing L2 syntax
and original ACA0 object calculus. The source's conservative
capture-avoidance guards are verified syntactically. -/
set_option autoImplicit false
set_option warningAsError true
namespace L2Logic.ACA0.Context
open L2Logic.L2 PALogic.Spec.PA PALogic.PAControls LogicCommon.Hilbert

def boundNums : L2.Form→List Nat
  | .eq .. | .lt .. | .mem ..=>[]
  | .imp p q=>boundNums p++boundNums q
  | .neg p | .all1 _ p=>boundNums p
  | .all0 x p=>x::boundNums p

theorem safeVarOfNoBind (x y : Nat) (p : L2.Form) (h : y∉boundNums p) :
    SafeSubst0 x (.var y) p := by
  induction p with
  | eq t u => trivial
  | lt t u => trivial
  | mem t X => trivial
  | imp p q ih jh =>
    simp only [boundNums,List.mem_append,not_or] at h
    exact ⟨ih h.1,jh h.2⟩
  | neg p ih=>exact ih h
  | all1 X p ih=>exact ih h
  | all0 z p ih =>
    simp only [boundNums,List.mem_cons,not_or] at h
    exact .inr ⟨by simpa [Term.vars,eq_comm] using h.1,ih h.2⟩

theorem boundNums_subst (p : L2.Form) (x : Nat) (s : Term) :
    boundNums (p.subst0 x s)=boundNums p := by
  induction p <;> simp_all [boundNums,L2.Form.subst0]
  split <;> simp_all [boundNums]

theorem termBack (t : Term) (x y : Nat) (_xy : x≠y) (h : y∉t.vars) :
    (t.subst x (.var y)).subst y (.var x)=t := by
  induction t with
  | var z =>
    by_cases hz : z=x
    · subst z; simp [Term.subst]
    · have hzy : z≠y:=by simpa [Term.vars,eq_comm] using h
      simp [Term.subst,hz,hzy]
  | zero=>rfl
  | succ t ih=>exact congrArg Term.succ (ih h)
  | add t u ih jh =>
    simp only [Term.vars,List.mem_append,not_or] at h
    simp [Term.subst,ih h.1,jh h.2]
  | mul t u ih jh =>
    simp only [Term.vars,List.mem_append,not_or] at h
    simp [Term.subst,ih h.1,jh h.2]

theorem formBack (p : L2.Form) (x y : Nat) (xy : x≠y)
    (f : y∉p.freeNumVars) (nbx : x∉boundNums p) (nby : y∉boundNums p) :
    (p.subst0 x (.var y)).subst0 y (.var x)=p := by
  induction p with
  | eq t u =>
    simp only [L2.Form.freeNumVars,List.mem_append,not_or] at f
    simp [L2.Form.subst0,termBack t x y xy f.1,termBack u x y xy f.2]
  | lt t u =>
    simp only [L2.Form.freeNumVars,List.mem_append,not_or] at f
    simp [L2.Form.subst0,termBack t x y xy f.1,termBack u x y xy f.2]
  | mem t X=>exact congrArg (fun v=>L2.Form.mem v X) (termBack t x y xy f)
  | imp p q ih jh =>
    simp only [L2.Form.freeNumVars,List.mem_append,not_or] at f
    simp only [boundNums,List.mem_append,not_or] at nbx nby
    simp [L2.Form.subst0,ih f.1 nbx.1 nby.1,jh f.2 nbx.2 nby.2]
  | neg p ih=>exact congrArg L2.Form.neg (ih f nbx nby)
  | all1 X p ih=>exact congrArg (L2.Form.all1 X) (ih f nbx nby)
  | all0 z p ih =>
    simp only [boundNums,List.mem_cons,not_or] at nbx nby
    have f' : y∉p.freeNumVars := by
      intro h; exact f (by simp [L2.Form.freeNumVars,h,nby.1])
    simp [L2.Form.subst0,Ne.symm nbx.1,Ne.symm nby.1,ih f' nbx.2 nby.2]

theorem termVarRemoved (t : Term) (x y : Nat) (xy : x≠y) :
    x∉(t.subst x (.var y)).vars := by
  induction t with
  | var z=>
    by_cases h : z=x
    · simp [Term.subst,h,Term.vars,xy]
    · simp [Term.subst,h,Term.vars,Ne.symm h]
  | zero=>simp [Term.subst,Term.vars]
  | succ t ih=>exact ih
  | add t u ih jh=>simp [Term.subst,Term.vars,ih,jh]
  | mul t u ih jh=>simp [Term.subst,Term.vars,ih,jh]

theorem formVarRemoved (p : L2.Form) (x y : Nat) (xy : x≠y) :
    x∉(p.subst0 x (.var y)).freeNumVars := by
  induction p with
  | eq t u =>simp [L2.Form.subst0,L2.Form.freeNumVars,termVarRemoved _ _ _ xy]
  | lt t u=>simp [L2.Form.subst0,L2.Form.freeNumVars,termVarRemoved _ _ _ xy]
  | mem t X=>exact termVarRemoved t x y xy
  | imp p q ih jh=>simp [L2.Form.subst0,L2.Form.freeNumVars,ih,jh]
  | neg p ih=>exact ih
  | all1 X p ih=>exact ih
  | all0 z p ih=>by_cases e : z=x <;> simp [L2.Form.subst0,L2.Form.freeNumVars,e,ih]

variable {T : L2.Form→Prop} {Γ : List L2.Form}

theorem ex0Rename {x y : Nat} {p : L2.Form} (xy : x≠y) (yf : y∉p.freeNumVars)
    (nbx : x∉boundNums p) (nby : y∉boundNums p) (d : D T Γ (.ex0 x p)) :
    D T Γ (.ex0 y (p.subst0 x (.var y))) := by
  let a := L2.Form.ex0 x p
  let b := L2.Form.ex0 y (p.subst0 x (.var y))
  have rule : D T [] (.imp a b) := by
    apply introImp
    have hp : D T [a] a:=hyp (by simp)
    apply ex0Elim hp
    · have e : (p.subst0 x (.var y)).subst0 y (.var x)=p := formBack p x y xy yf nbx nby
      have sb : SafeSubst0 y (.var x) (p.subst0 x (.var y)) :=
        safeVarOfNoBind _ _ _ (by rwa [boundNums_subst])
      exact ex0Intro sb (by rw [e]; exact hyp (by simp))
    · intro f hf; have e : f=a:=by simpa using hf
      subst f
      simp [a,L2.Form.ex0,L2.Form.freeNumVars]
    · have h:=formVarRemoved p x y xy
      simp [b,L2.Form.ex0,L2.Form.freeNumVars,h]
  exact mp (weaken rule (by simp)) d

theorem all0Rename {x y : Nat} {p : L2.Form} (yf : y∉p.freeNumVars)
    (nby : y∉boundNums p) (d : D T Γ (.all0 x p)) :
    D T Γ (.all0 y (p.subst0 x (.var y))) := by
  let a := L2.Form.all0 x p
  have rule : D T [] (.imp a (.all0 y (p.subst0 x (.var y)))) := by
    apply introImp
    apply gen0 (all0Elim (hyp (by simp) : D T [a] a) (.var y) (safeVarOfNoBind x y p nby))
    intro f hf; have e : f=a:=by simpa using hf
    subst f
    simp [a,L2.Form.freeNumVars,yf]
  exact mp (weaken rule (by simp)) d

#print axioms ex0Rename
#print axioms all0Rename
end L2Logic.ACA0.Context

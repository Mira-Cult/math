import PRAL2BridgeMathlib436.LiteralFixedSyntaxModel

/-! The numerical code printer's variable-2 template retains every
binder choice: variable 2 is below the compiler's reserved floor 11.
All code equalities below hold on nonstandard numeral inputs. -/
set_option autoImplicit false
set_option warningAsError true
namespace L2Logic.CodedOmega.Literal
open PALogic.Spec.PA PALogic.PAControls PALogic.PRRepresentation
open Aperture.Bridge Aperture.Code Aperture.PRA Aperture.PRA.Packed
open scoped Aperture.PRA.Packed
open ModelArithmetic

def highNames (xs : List Nat) := xs.filter (fun v=>decide (11<v))

structure TermTemplate where
  family : TermCodeFamily
  template : PALogic.Spec.PA.Term
  read : ∀ (M : Type) [Ops M] [Model M],∀ n : M,
    at1 family.program n=subTermM (lit 2) (numeralM n) (lit (termCode template))
  high : highNames template.vars=highNames (family.term 0).vars

def TermTemplate.const (t : PALogic.Spec.PA.Term) (h:2∉t.vars) : TermTemplate :=
  ⟨.const t,t,fun M _ _ n=>by
    rw [TermCodeFamily.const,at1,constE,fixedTermSubNoVar t 2 (numeralM n) h],rfl⟩

def TermTemplate.number : TermTemplate :=
  ⟨.number,.var 2,fun M _ _ n=>by
    change numeralM n=subTermM (lit 2) (numeralM n) (lit (termCode (.var 2)))
    rw [termCode,litCodeOne,subTermVar,ite_eq_left rfl],rfl⟩

def TermTemplate.succ (t : TermTemplate) : TermTemplate :=
  ⟨t.family.succ,.succ t.template,fun M _ _ n=>by
    change at1 (tagOne 2 t.family.program) n=subTermM _ _ (lit (termCode (.succ t.template)))
    rw [at1,tagOne,pairE,constE,termCode,litCodeOne,subTermSucc]
    exact congrArg (codeOneM 2) (t.read M n),t.high⟩

def TermTemplate.add (t u : TermTemplate) : TermTemplate :=
  ⟨t.family.add u.family,.add t.template u.template,fun M _ _ n=>by
    change at1 (tagPair 3 t.family.program u.family.program) n=_
    rw [at1,tagPair,pairE,pairE,constE,termCode,litCodeTwo,subTermBin 3 (Or.inl rfl)]
    change codeTwoM 3 (at1 t.family.program n) (at1 u.family.program n)=_
    rw [t.read M n,u.read M n],
    by
      change highNames (t.template.vars++u.template.vars)=highNames ((t.family.term 0).vars++(u.family.term 0).vars)
      unfold highNames
      simp only [List.filter_append]
      exact congrArg₂ List.append t.high u.high⟩

def TermTemplate.mul (t u : TermTemplate) : TermTemplate :=
  ⟨t.family.mul u.family,.mul t.template u.template,fun M _ _ n=>by
    change at1 (tagPair 4 t.family.program u.family.program) n=_
    rw [at1,tagPair,pairE,pairE,constE,termCode,litCodeTwo,subTermBin 4 (Or.inr rfl)]
    change codeTwoM 4 (at1 t.family.program n) (at1 u.family.program n)=_
    rw [t.read M n,u.read M n],
    by
      change highNames (t.template.vars++u.template.vars)=highNames ((t.family.term 0).vars++(u.family.term 0).vars)
      unfold highNames
      simp only [List.filter_append]
      exact congrArg₂ List.append t.high u.high⟩

theorem maxVarAppend (xs ys : List Nat) : maxVar (xs++ys)=max (maxVar xs) (maxVar ys) := by
  induction xs with
  | nil=>simp [maxVar]
  | cons x xs ih=>simp only [List.cons_append,maxVar,ih,Nat.max_assoc]

theorem highNamesMax (xs : List Nat) : max 11 (maxVar xs)=max 11 (maxVar (highNames xs)) := by
  induction xs with
  | nil=>rfl
  | cons x xs ih=>
    unfold highNames at ih ⊢
    simp only [List.filter_cons,maxVar,decide_eq_true_eq]
    split
    · rw [maxVar]
      omega
    · omega

theorem highFlatMap {m : Nat} (ts : Fin m→TermTemplate) :
    highNames ((List.ofFn (fun i=>(ts i).template)).flatMap PALogic.Spec.PA.Term.vars)=
      highNames ((List.ofFn (fun i=>(ts i).family.term 0)).flatMap PALogic.Spec.PA.Term.vars) := by
  induction m with
  | zero=>rfl
  | succ m ih=>
    simp only [List.ofFn_succ,List.flatMap_cons,highNames,List.filter_append]
    exact congrArg₂ List.append ((ts 0).high) (ih (fun i=>ts i.succ))

theorem templateBound {m : Nat} (ts : Fin m→TermTemplate) (out : TermTemplate) :
    bound (fun i=>(ts i).template) out.template=bound (fun i=>(ts i).family.term 0) (out.family.term 0) := by
  change max 11 (maxVar (out.template.vars ++ (List.ofFn (fun i=>(ts i).template)).flatMap PALogic.Spec.PA.Term.vars))+1=
    max 11 (maxVar ((out.family.term 0).vars ++ (List.ofFn (fun i=>(ts i).family.term 0)).flatMap PALogic.Spec.PA.Term.vars))+1
  rw [highNamesMax (out.template.vars ++ _),highNamesMax ((out.family.term 0).vars ++ _)]
  unfold highNames
  simp only [List.filter_append]
  change max 11 (maxVar (highNames out.template.vars++highNames _))+1=
    max 11 (maxVar (highNames (out.family.term 0).vars++highNames _))+1
  rw [out.high,highFlatMap]

#print axioms TermTemplate.number
#print axioms templateBound
end L2Logic.CodedOmega.Literal

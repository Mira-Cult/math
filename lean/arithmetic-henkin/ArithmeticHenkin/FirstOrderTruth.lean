import ArithmeticHenkin.FirstOrderFreshRepresentative
import L2Logic.PRGraphInduction

/-! Actual first-order truth lemma for arithmetical named source
formulas. Quantifier instances use finite-avoidance representatives,
so even shadowed original binders are interpreted without capture. -/
set_option autoImplicit false
set_option linter.unusedSimpArgs false
namespace L2Logic.ACA0.FirstOrder
open L2Logic.L2
open PALogic.Spec.PA (Term)
open L2Logic.ACA0.Context (boundNums safeVarOfNoBind)
open L2Logic.ACA0.DefinableSets
variable {T : Form→Prop} (s : Seed T)
noncomputable section

def canonEnv : Nat→Number s:=fun i=>mkNumber s (.var i)
def canonSets : SEnv (arithmetic s) (predicate s 0) (predicate s 1):=
  baseSets (arithmetic s) (predicate s 0) (predicate s 1)

theorem termCanonical (t:Term):termEval (arithmetic s) (canonEnv s) t=mkNumber s t:=by
  induction t with
  | var | zero=>rfl
  | succ t ih=>simp only [termEval,ih,succExact]
  | add t u ih jh=>simp only [termEval,ih,jh,addExact]
  | mul t u ih jh=>simp only [termEval,ih,jh,mulExact]

def depth : Form→Nat
  | .eq .. | .lt .. | .mem ..=>0
  | .imp p q=>max (depth p) (depth q)+1
  | .neg p | .all0 _ p | .all1 _ p=>depth p+1

theorem depthSubst (p:Form)(x:Nat)(t:Term):depth (p.subst0 x t)=depth p:=by
  induction p with
  | eq | lt | mem=>rfl
  | imp p q ih jh=>simp [Form.subst0,depth,ih,jh]
  | neg p ih | all1 _ p ih=>simp [Form.subst0,depth,ih]
  | all0 y p ih=>by_cases h:y=x <;> simp [Form.subst0,depth,h,ih]
theorem setNamesSubst (p:Form)(x:Nat)(t:Term):(p.subst0 x t).freeSetVars=p.freeSetVars:=by
  induction p with
  | eq | lt | mem=>rfl
  | imp p q ih jh=>simp [Form.subst0,Form.freeSetVars,ih,jh]
  | neg p ih | all1 _ p ih=>simp [Form.subst0,Form.freeSetVars,ih]
  | all0 y p ih=>by_cases h:y=x <;> simp [Form.subst0,Form.freeSetVars,h,ih]

def twoNames (p:Form):Prop:=∀ X∈p.freeSetVars,X=0∨X=1

theorem truthCanonicalAt (n:Nat) : ∀ (p:Form),depth p=n→IsArith p→twoNames p→
    (holds (arithmetic s) p (canonEnv s) (canonSets s)↔s.Has p) := by
  induction n using Nat.strongRecOn with
  | ind n ih=>
    intro p de hp hs
    cases p with
      | eq t u=>simp only [holds,termCanonical,numberEqual]
      | lt t u=>simp only [holds,termCanonical,lessExact]
      | mem t X=>
        have e:=hs X (by simp [Form.freeSetVars])
        rcases e with rfl|rfl
        · simp [holds,termCanonical,canonSets,baseSets,predicateExact]
        · simp [holds,termCanonical,canonSets,baseSets,predicateExact]
      | imp p q=>
        have sp:twoNames p:=fun X h=>hs X (List.mem_append_left _ h)
        have sq:twoNames q:=fun X h=>hs X (List.mem_append_right _ h)
        simp only [holds,ih (depth p) (by rw [←de];exact Nat.lt_succ_of_le (Nat.le_max_left _ _)) p rfl hp.1 sp,ih (depth q) (by rw [←de];exact Nat.lt_succ_of_le (Nat.le_max_right _ _)) q rfl hp.2 sq,s.hasImp]
      | neg p=>simp only [holds,ih (depth p) (by rw [←de];simp [depth]) p rfl hp hs,s.hasNeg]
      | all1=>contradiction
      | all0 x p=>
        change (∀ v,holds (arithmetic s) p (upd (canonEnv s) x v) (canonSets s))↔_
        constructor
        · intro every
          apply Classical.byContradiction
          intro bad
          obtain ⟨y,_,_,fresh,deny⟩:=s.absentAll bad
          have safe:=safeVarOfNoBind x y p fresh
          have subAr:=L2Logic.ACA0.Context.arithSubstitution p x (.var y) hp
          have subNames:twoNames (p.subst0 x (.var y)):=by unfold twoNames;rw [setNamesSubst];exact hs
          have h:=every (mkNumber s (.var y))
          have hh:holds (arithmetic s) (p.subst0 x (.var y)) (canonEnv s) (canonSets s):=by
            apply (holds_subst0 (arithmetic s) p x (.var y) safe _ _).mpr
            rw [termCanonical]
            exact h
          exact deny ((ih _ (by rw [depthSubst,←de];simp [depth]) _ rfl subAr subNames).mp hh)
        · intro hall v
          obtain ⟨y,fresh,eq⟩:=freshRepresentative s v (boundNums p)
          have safe:=safeVarOfNoBind x y p fresh
          have subAr:=L2Logic.ACA0.Context.arithSubstitution p x (.var y) hp
          have subNames:twoNames (p.subst0 x (.var y)):=by unfold twoNames;rw [setNamesSubst];exact hs
          have hh:=(ih _ (by rw [depthSubst,←de];simp [depth]) _ rfl subAr subNames).mpr (s.hasAllElim hall (.var y) safe)
          have h:=(holds_subst0 (arithmetic s) p x (.var y) safe _ _).mp hh
          rw [termCanonical,eq] at h
          exact h
theorem truthCanonical (p:Form)(hp:IsArith p)(hs:twoNames p):
    holds (arithmetic s) p (canonEnv s) (canonSets s)↔s.Has p :=
  truthCanonicalAt s (depth p) p rfl hp hs
#print axioms truthCanonical
end
end L2Logic.ACA0.FirstOrder

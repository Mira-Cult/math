import ArithmeticCalculusL2.ACAStatement
import L2Logic.Semantics
set_option autoImplicit false
namespace LeanToStock
open ArithmeticCalculusL2.Scoped ArithmeticCalculusL2.Named
open L2Logic.L2 PALogic.Spec.PA

/-- Independent ordinary standard semantics of the actual scoped Stock
syntax. The target formula in a Typed certificate is exactly its raw image. -/
def numValue {n : Nat} (ν : Fin n→Nat) : N n→Nat
  | .atN i=>ν i
  | .zero=>0
  | .succ t=>numValue ν t+1
  | .add t u=>numValue ν t+numValue ν u
  | .mul t u=>numValue ν t*numValue ν u

def scopedMeaning : {n r : Nat}→(Fin n→Nat)→(Fin r→Nat→Prop)→F n r→Prop
  | _,_,_,_,.bot=>False
  | _,_,ν,_,.eq a b=>numValue ν a=numValue ν b
  | _,_,_,s,.same X Y=>s X=s Y
  | _,_,ν,s,.bit a X=>s X (numValue ν a)
  | _,_,ν,s,.neg p=>¬scopedMeaning ν s p
  | _,_,ν,s,.imp p q=>scopedMeaning ν s p→scopedMeaning ν s q
  | _,_,ν,s,.and p q=>scopedMeaning ν s p∧scopedMeaning ν s q
  | _,_,ν,s,.or p q=>scopedMeaning ν s p∨scopedMeaning ν s q
  | _,_,ν,s,.allN p=>∀ x,scopedMeaning (Fin.cases x ν) s p
  | _,_,ν,s,.exN p=>∃ x,scopedMeaning (Fin.cases x ν) s p
  | _,_,ν,s,.allR p=>∀ X : Nat→Prop,scopedMeaning ν (Fin.cases X s) p
  | _,_,ν,s,.exR p=>∃ X : Nat→Prop,scopedMeaning ν (Fin.cases X s) p

theorem numValueRun {n m : Nat} (t : N n) (h : Num n m) (ν : Fin m→Nat) :
    numValue ν (t.run h)=numValue (fun i=>numValue ν (h i)) t := by
  induction t <;> simp only [N.run,numValue, *]

theorem numValueShift {n : Nat} (t : N n) (ν : Fin n→Nat) (x : Nat) :
    numValue (Fin.cases x ν) t.num=numValue ν t := by
  rw [numValueRun]
  rfl

theorem namedNumberMeaning {n : Nat} (t : Term) (ρ : Nat→N n) (ν : Fin n→Nat) :
    numValue ν (number ρ t)=t.eval (fun i=>numValue ν (ρ i)) := by
  induction t <;> simp only [number,numValue,Term.eval, *]

theorem numUpMeaning {n : Nat} (ρ : Nat→N n) (ν : Fin n→Nat) (x v : Nat) :
    (fun i=>numValue (Fin.cases v ν) (numUp ρ x i)) =
      Env.update (fun i=>numValue ν (ρ i)) x v := by
  funext i
  unfold numUp putName Env.update
  split
  · rfl
  · exact numValueShift _ _ _

theorem setUpMeaning {r : Nat} (σ : Nat→Fin r) (s : Fin r→Nat→Prop)
    (X : Nat) (v : Nat→Prop) :
    (fun i=>Fin.cases v s (setUp σ X i))=SetEnv.update (fun i=>s (σ i)) X v := by
  funext i
  unfold setUp putName SetEnv.update
  split <;> rfl

theorem scopedNamedMeaning {n r : Nat} (p : L2Logic.L2.Form) (ρ : Nat→N n)
    (σ : Nat→Fin r) (ν : Fin n→Nat) (s : Fin r→Nat→Prop) :
    scopedMeaning ν s (formula ρ σ p) ↔
      p.holds (fun i=>numValue ν (ρ i)) (fun i=>s (σ i)) := by
  induction p generalizing n r with
  | eq t u=>simp only [formula,scopedMeaning,L2Logic.L2.Form.holds,namedNumberMeaning]
  | lt t u=>
    simp only [formula,less,scopedMeaning,numValue,numValueShift,Fin.cases_zero,L2Logic.L2.Form.holds,namedNumberMeaning]
    constructor
    · rintro ⟨x,h⟩
      omega
    · intro h
      refine ⟨(Term.eval (fun i=>numValue ν (ρ i)) u)-
        (Term.eval (fun i=>numValue ν (ρ i)) t)-1,?_⟩
      omega
  | mem t X=>simp only [formula,scopedMeaning,L2Logic.L2.Form.holds,namedNumberMeaning]
  | imp p q ph qh=>simp only [formula,scopedMeaning,L2Logic.L2.Form.holds,ph,qh]
  | neg p ph=>simp only [formula,scopedMeaning,L2Logic.L2.Form.holds,ph]
  | all0 x p ph=>
    simp only [formula,scopedMeaning,L2Logic.L2.Form.holds]
    exact forall_congr' fun v=>by rw [ph,numUpMeaning]
  | all1 X p ph=>
    simp only [formula,scopedMeaning,L2Logic.L2.Form.holds]
    exact forall_congr' fun v=>by rw [ph,setUpMeaning]

#print axioms scopedNamedMeaning
end LeanToStock

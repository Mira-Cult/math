import ArithmeticHenkin.DefinableSyntax

/-! Turn the finite definability syntax into actual original L2
arithmetical formulas. Parameter names are odd, quantified variables
even, so every capture-avoidance fact is explicit. -/
set_option autoImplicit false
set_option linter.unusedSimpArgs false
namespace L2Logic.ACA0.DefinableSets
open L2Logic.L2
open PALogic.Spec.PA (Term)
universe u
variable {M : Type u}
def Expr.constants {n : Nat} : Expr M n→List M
  | .at _ | .zero=>[]
  | .constant v=>[v]
  | .succ t=>t.constants
  | .add t s | .mul t s=>t.constants++s.constants

def Expr.print {n : Nat} (name : M→Nat) (ρ : Fin n→Nat) : Expr M n→Term
  | .at i=>.var (ρ i)
  | .constant v=>.var (name v)
  | .zero=>.zero
  | .succ t=>.succ (t.print name ρ)
  | .add t s=>.add (t.print name ρ) (s.print name ρ)
  | .mul t s=>.mul (t.print name ρ) (s.print name ρ)

theorem Expr.printEval (A : Arithmetic M) {n : Nat} (name : M→Nat) (ρ : Fin n→Nat)
    (t : Expr M n) (a : Nat→M) (h:∀ c∈t.constants,a (name c)=c) :
    termEval A a (t.print name ρ)=t.eval A (fun i=>a (ρ i)) := by
  induction t with
  | «at» | zero=>rfl
  | constant c=>exact h c (by simp [Expr.constants])
  | succ t ih=>simp only [Expr.constants] at h; simp [Expr.print,termEval,Expr.eval,ih h]
  | add t s ih jh | mul t s ih jh =>
    simp only [Expr.constants,List.mem_append] at h
    simp [Expr.print,termEval,Expr.eval,ih (fun c hc=>h c (.inl hc)),jh (fun c hc=>h c (.inr hc))]

def Syntax.constants : {n : Nat}→Syntax M n→List M
  | _,.eq t s | _,.less t s=>t.constants++s.constants
  | _,.left t | _,.right t=>t.constants
  | _,.imp p q=>p.constants++q.constants
  | _,.neg p | _,.all p=>p.constants

def Syntax.print (name : M→Nat) : {n : Nat}→(Fin n→Nat)→Syntax M n→Form
  | _,ρ,.eq t s=>.eq (t.print name ρ) (s.print name ρ)
  | _,ρ,.less t s=>.lt (t.print name ρ) (s.print name ρ)
  | _,ρ,.left t=>.mem (t.print name ρ) 0
  | _,ρ,.right t=>.mem (t.print name ρ) 1
  | _,ρ,.imp p q=>.imp (print name ρ p) (print name ρ q)
  | _,ρ,.neg p=>.neg (print name ρ p)
  | n,ρ,.all p=>.all0 (2*n) (print name (Fin.cases (2*n) ρ) p)

theorem Syntax.printArith {n : Nat} (name : M→Nat) (ρ : Fin n→Nat) (p : Syntax M n) :
    IsArith (p.print name ρ) := by
  induction p with
  | eq | less | left | right=>trivial
  | imp p q ih jh=>exact ⟨ih ρ,jh ρ⟩
  | neg p ih=>exact ih ρ
  | all p ih=>exact ih (Fin.cases _ ρ)

def baseSets (A : Arithmetic M) (P Q : M→Prop) : Nat→DSet A P Q :=
  fun X=>if X=0 then ⟨P,Def.left (.at 0)⟩ else ⟨Q,Def.right (.at 0)⟩

theorem Syntax.printTruth (A : Arithmetic M) (P Q : M→Prop) {n : Nat}
    (p : Syntax M n) (name : M→Nat) (ρ : Fin n→Nat) (a : Nat→M)
    (low : ∀ i,ρ i<2*n) (odd : ∀ c∈p.constants,name c%2=1)
    (ha : ∀ c∈p.constants,a (name c)=c) :
    holds A (p.print name ρ) a (baseSets A P Q)↔p.truth A P Q (fun i=>a (ρ i)) := by
  induction p generalizing a with
  | eq t s | less t s=>
    simp only [Syntax.constants,List.mem_append] at ha
    simp only [Syntax.print,holds,Syntax.truth,Expr.printEval A name ρ t a (fun c h=>ha c (.inl h)),
      Expr.printEval A name ρ s a (fun c h=>ha c (.inr h))]
  | left t | right t=>
    simp only [Syntax.constants] at ha
    simp only [Syntax.print,holds,Syntax.truth,Expr.printEval A name ρ t a ha,baseSets]
    rfl
  | imp p q ih jh=>
    simp only [Syntax.constants,List.mem_append] at ha odd
    simp only [Syntax.print,holds,Syntax.truth,ih ρ a low (fun c h=>odd c (.inl h)) (fun c h=>ha c (.inl h)),
      jh ρ a low (fun c h=>odd c (.inr h)) (fun c h=>ha c (.inr h))]
  | neg p ih=>simp only [Syntax.print,holds,Syntax.truth,ih ρ a low odd ha]
  | @all n p ih=>
    simp only [Syntax.print,holds,Syntax.truth]
    apply forall_congr'
    intro v
    have hlow : ∀ i : Fin (n+1),Fin.cases (2*n) ρ i<2*(n+1) := by
      intro i;cases i using Fin.cases with
      | zero=>simp
      | succ i=>simp;have :=low i;omega
    have hconst : ∀ c∈p.constants,upd a (2*n) v (name c)=c := by
      intro c h
      have hn:name c≠2*n:=by have :=odd c h;omega
      rw [show upd a (2*n) v (name c)=a (name c) by simp [upd,hn]]
      exact ha c h
    rw [ih (Fin.cases (2*n) ρ) (upd a (2*n) v) hlow odd hconst]
    have he:(fun i=>upd a (2*n) v (Fin.cases (2*n) ρ i))=Fin.cases v (fun i=>a (ρ i)) := by
      funext i
      cases i using Fin.cases with
      | zero=>simp [upd]
      | succ i=>have hn:ρ i≠2*n:=Nat.ne_of_lt (low i);simp [upd,hn]
    rw [he]

#print axioms Syntax.printArith
#print axioms Syntax.printTruth
end L2Logic.ACA0.DefinableSets

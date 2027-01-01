import ArchiveTypedSemantics
import ModeAcaNormal
import ModeLKRaw
import ArithmeticCalculusL2.Normalization

/-! Exact named/modern-scoped/raw crosswalk for the first-order
fragment of the archive's independent scoped syntax. -/
set_option autoImplicit false
set_option linter.unusedSimpArgs false
namespace Subclock.Deduction.Model
open L2Logic.L2
open L2Logic.ACA0.DefinableSets
open PALogic.Spec.PA (Term)

variable {M:Type}(A:Arithmetic M){P Q:M→Prop}
variable {n r:Nat}

def modernN : N n→ArithmeticCalculusL2.Scoped.N n
  | .atN i=>.atN i
  | .zero=>.zero
  | .succ t=>.succ (modernN t)
  | .add t u=>.add (modernN t) (modernN u)
  | .mul t u=>.mul (modernN t) (modernN u)

def modernF : {n r:Nat}→F n r→ArithmeticCalculusL2.Scoped.F n r
  | _,_,.bot=>.bot
  | _,_,.eq t u=>.eq (modernN t) (modernN u)
  | _,_,.same X Y=>.same X Y
  | _,_,.bit t X=>.bit (modernN t) X
  | _,_,.neg p=>.neg (modernF p)
  | _,_,.imp p q=>.imp (modernF p) (modernF q)
  | _,_,.and p q=>.and (modernF p) (modernF q)
  | _,_,.or p q=>.or (modernF p) (modernF q)
  | _,_,.allN p=>.allN (modernF p)
  | _,_,.exN p=>.exN (modernF p)
  | _,_,.allR p=>.allR (modernF p)
  | _,_,.exR p=>.exR (modernF p)

theorem modernNRaw (t:N n):(modernN t).raw=t.raw:=by
  induction t <;> simp [modernN,N.raw,ArithmeticCalculusL2.Scoped.N.raw, *]
theorem modernFRaw (p:F n r):(modernF p).raw=p.raw:=by
  induction p <;> simp [modernF,F.raw,ArithmeticCalculusL2.Scoped.F.raw,modernNRaw, *]

def printN (ρ:Fin n→Nat):N n→Term
  | .atN i=>.var (ρ i)
  | .zero=>.zero
  | .succ t=>.succ (printN ρ t)
  | .add t u=>.add (printN ρ t) (printN ρ u)
  | .mul t u=>.mul (printN ρ t) (printN ρ u)

def printF : {n r:Nat}→(Fin n→Nat)→(Fin r→Nat)→F n r→Form
  | _,_,_,_,.bot=>.bot
  | _,_,ρ,_,.eq t u=>.eq (printN ρ t) (printN ρ u)
  | _,_,_,_,.same _ _=>.bot
  | _,_,ρ,σ,.bit t X=>.mem (printN ρ t) (σ X)
  | _,_,ρ,σ,.neg p=>.neg (printF ρ σ p)
  | _,_,ρ,σ,.imp p q=>.imp (printF ρ σ p) (printF ρ σ q)
  | _,_,ρ,σ,.and p q=>.and (printF ρ σ p) (printF ρ σ q)
  | _,_,ρ,σ,.or p q=>.or (printF ρ σ p) (printF ρ σ q)
  | n,_,ρ,σ,.allN p=>.all0 n (printF (Fin.cases n ρ) σ p)
  | n,_,ρ,σ,.exN p=>.ex0 n (printF (Fin.cases n ρ) σ p)
  | _,r,ρ,σ,.allR p=>.all1 r (printF ρ (Fin.cases r σ) p)
  | _,r,ρ,σ,.exR p=>.ex1 r (printF ρ (Fin.cases r σ) p)

theorem printArith (p:F n r)(h:p.setDegree=0)(ρ:Fin n→Nat)(σ:Fin r→Nat):
    IsArith (printF ρ σ p):=by
  induction p with
  | bot | eq | same | bit=>trivial
  | neg p ih=>exact ih (bumpZero h) ρ σ
  | imp p q ih jh | and p q ih jh | or p q ih jh=>
    have e:=bumpZero h
    have hp:p.setDegree=0:=by omega
    have hq:q.setDegree=0:=by omega
    exact ⟨ih hp ρ σ,jh hq ρ σ⟩
  | allN p ih | exN p ih=>exact ih (bumpZero h) (Fin.cases _ ρ) σ
  | allR p | exR p=>simp [F.setDegree] at h

theorem printSets (p:F n r)(h:p.setDegree=0)(ρ:Fin n→Nat)(σ:Fin r→Nat):
    ∀ X∈(printF ρ σ p).freeSetVars,∃ i,σ i=X:=by
  induction p with
  | bot | eq | same=>simp [printF,Form.bot,Form.freeSetVars]
  | bit t i=>intro X hx; exact ⟨i,by simpa [printF,Form.freeSetVars,eq_comm] using hx⟩
  | neg p ih=>exact ih (bumpZero h) ρ σ
  | imp p q ih jh | and p q ih jh | or p q ih jh=>
    have e:=bumpZero h
    have hp:p.setDegree=0:=by omega
    have hq:q.setDegree=0:=by omega
    intro X hx
    simp only [printF,Form.and,Form.or,Form.freeSetVars,List.mem_append] at hx
    exact hx.elim (ih hp ρ σ X) (jh hq ρ σ X)
  | allN p ih | exN p ih=>exact ih (bumpZero h) (Fin.cases _ ρ) σ
  | allR p | exR p=>simp [F.setDegree] at h

theorem printNEval (t:N n)(ρ:Fin n→Nat)(a:Nat→M):
    termEval A a (printN ρ t)=eval A t (fun i=>a (ρ i)):=by
  induction t <;> simp [printN,termEval,eval,expression,Expr.eval, *]

theorem holdEx0 (a:Nat→M)(b:SEnv A P Q)(x:Nat)(p:Form):
    holds A (.ex0 x p) a b↔∃ v,holds A p (upd a x v) b:=by
  change (¬∀ v,¬holds A p (upd a x v) b)↔_
  exact ⟨fun h=>Classical.byContradiction fun n=>h (fun v hv=>n ⟨v,hv⟩),fun ⟨v,h⟩ f=>f v h⟩

theorem printTruth (p:F n r)(h:p.setDegree=0)(normal:p.noSetEq)
    (ρ:Fin n→Nat)(σ:Fin r→Nat)(a:Nat→M)(b:SEnv A P Q)(low:∀ i,ρ i<n):
    holds A (printF ρ σ p) a b↔truth A p (fun i=>a (ρ i)) (fun i=>b (σ i)):=by
  induction p generalizing a with
  | bot=>change (¬A.zero=A.zero)↔False;exact ⟨fun e=>e rfl,False.elim⟩
  | eq | bit=>simp only [printF,holds,truth,printNEval]
  | same=>contradiction
  | neg p ih=>simp only [printF,holds,truth,ih (bumpZero h) normal ρ σ a low]
  | imp p q ih jh | and p q ih jh | or p q ih jh=>
    have e:=bumpZero h
    have hp:p.setDegree=0:=by omega
    have hq:q.setDegree=0:=by omega
    simp only [printF,holds,holdAnd,holdOr,truth,ih hp normal.1 ρ σ a low,jh hq normal.2 ρ σ a low]
  | @allN n r p ih | @exN n r p ih=>
    simp only [printF,holds,holdEx0,truth]
    have lo:∀ i:Fin (n+1),Fin.cases n ρ i<n+1:=by
      intro i
      cases i using Fin.cases with
      | zero=>simp
      | succ i=>simp;have :=low i;omega
    have eq (v:M):(fun i=>upd a n v (Fin.cases n ρ i))=Fin.cases v (fun i=>a (ρ i)):=by
      funext i;cases i using Fin.cases with
      | zero=>simp [upd]
      | succ i=>have n:=Nat.ne_of_lt (low i);simp [upd,n]
    simp only [ih (bumpZero h) normal (Fin.cases n ρ) σ _ lo,eq]
  | allR p | exR p=>simp [F.setDegree] at h

theorem printNParity (t:N n)(ρ:Fin n→Nat)(a:Nat→ArithmeticCalculusL2.Scoped.N n)
    (h:∀ i,a (ρ i)=.atN i):
    ArithmeticCalculusL2.Named.number a (printN ρ t)=modernN t:=by
  induction t <;> simp [printN,ArithmeticCalculusL2.Named.number,modernN,h, *]

theorem printParity (p:F n r)(h:p.setDegree=0)(normal:p.noSetEq)
    (ρ:Fin n→Nat)(σ:Fin r→Nat)(a:Nat→ArithmeticCalculusL2.Scoped.N n)(b:Nat→Fin r)
    (low:∀ i,ρ i<n)(an:∀ i,a (ρ i)=.atN i)(bn:∀ i,b (σ i)=i):
    ArithmeticCalculusL2.Named.formula a b (printF ρ σ p)=(modernF p).normalize:=by
  induction p with
  | bot=>rfl
  | eq | bit=>simp only [printF,ArithmeticCalculusL2.Named.formula,modernF,ArithmeticCalculusL2.Scoped.F.normalize,printNParity _ _ _ an,bn]
  | same=>contradiction
  | neg p ih=>simp only [printF,ArithmeticCalculusL2.Named.formula,modernF,ArithmeticCalculusL2.Scoped.F.normalize,ih (bumpZero h) normal ρ σ a b low an bn]
  | imp p q ih jh | and p q ih jh | or p q ih jh=>
    have e:=bumpZero h
    have hp:p.setDegree=0:=by omega
    have hq:q.setDegree=0:=by omega
    simp only [printF,ArithmeticCalculusL2.Named.formula,Form.and,Form.or,modernF,ArithmeticCalculusL2.Scoped.F.normalize,ih hp normal.1 ρ σ a b low an bn,jh hq normal.2 ρ σ a b low an bn]
  | @allN n r p ih | @exN n r p ih=>
    have lo:∀ i:Fin (n+1),Fin.cases n ρ i<n+1:=by
      intro i;cases i using Fin.cases with
      | zero=>simp
      | succ i=>simp;have:=low i;omega
    have en:∀ i:Fin (n+1),ArithmeticCalculusL2.Named.numUp a n (Fin.cases n ρ i)=ArithmeticCalculusL2.Scoped.N.atN i:=by
      intro i;cases i using Fin.cases with
      | zero=>simp [ArithmeticCalculusL2.Named.numUp,ArithmeticCalculusL2.Named.putName]
      | succ i=>have ne:=Nat.ne_of_lt (low i);simp [ArithmeticCalculusL2.Named.numUp,ArithmeticCalculusL2.Named.putName,ne,an];rfl
    simp only [printF,Form.ex0,ArithmeticCalculusL2.Named.formula,modernF,ArithmeticCalculusL2.Scoped.F.normalize,ih (bumpZero h) normal (Fin.cases n ρ) σ (ArithmeticCalculusL2.Named.numUp a n) b lo en bn]
  | allR p | exR p=>simp [F.setDegree] at h

#print axioms modernFRaw
#print axioms printTruth
#print axioms printParity
end Subclock.Deduction.Model

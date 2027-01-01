import OrdinalAnalysisAdaptersPAClockReflection436.ReceiptNumeralSubstitution
import OrdinalAnalysisAdaptersGoodsteinMathlib436.NativeGoodsteinProduct
import PALogic.PRRepresentation

/-! Source PR graph soundness in arbitrary PRA models: model-valued
environment assignment and the actual Gödel beta slot equation. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 5000000
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
namespace PALogic.PRRepresentation.Model
open PALogic.Spec.PA PALogic.Spec.TraceEncoding
open PALogic.Spec.PA.NumericSyntax.Model
open PALogic.Spec.PA.NumericSyntax.Model.General
open Aperture.PRA Aperture.PRA.Packed Aperture.Code Aperture.Bridge
open L2Logic.CodedOmega.Literal.L2Transfer.ArithLaws
open scoped Aperture.PRA.Packed
variable {M : Type} [Ops M] [Aperture.PRA.Model M]
attribute [local instance] Classical.propDecidable

local notation "H" => General.Form.holds
local notation "V" => termValueM
local notation "E" => General.Env M

theorem andH (p q : Form) (e : E) : H e (.and p q)↔H e p∧H e q := by
  change ¬(H e p→¬H e q)↔_
  by_cases a:H e p <;> by_cases b:H e q <;> simp [a,b]

theorem exH (x:Nat) (p:Form)(e:E) : H e (.ex x p)↔∃ v:M,H (e.update x v) p := by
  change (¬∀ v:M,¬ H (e.update x v) p)↔_
  exact Classical.not_forall_not

theorem bAllH (x:Nat) (b:Term)(p:Form)(e:E)(h:x∉b.vars) :
    H e (.bAll x b p)↔∀ v:M,v<ₚ V e b→H (e.update x v) p := by
  change (∀ v:M,V (e.update x v) (.var x)<ₚ V (e.update x v) b→H (e.update x v) p)↔_
  apply forall_congr' fun v=>?_
  rw [eval_update_of_not_mem _ _ _ _ h]
  simp [termValueM,General.Env.update]

theorem bExH (x:Nat) (b:Term)(p:Form)(e:E)(h:x∉b.vars) :
    H e (.bEx x b p)↔∃ v:M,v<ₚ V e b∧H (e.update x v) p := by
  rw [Form.bEx,exH]
  apply exists_congr fun v=>?_
  rw [andH]
  change (V (e.update x v) (.var x)<ₚ V (e.update x v) b ∧ H (e.update x v) p)↔_
  rw [eval_update_of_not_mem _ _ _ _ h]
  simp [termValueM,General.Env.update]

theorem valueNum (e : E) (n : Nat) : V e (.num n)=lit n := by
  induction n with
  | zero=>rfl
  | succ n ih=>change S (V e (.num n))=S (lit n);rw [ih]

theorem valueUpdateHigh (e:E) (t:Term) (lo x:Nat) (v:M)
    (h : ∀ y∈t.vars,y<lo) (hx:lo≤x) : V (e.update x v) t=V e t :=
  eval_update_of_not_mem _ _ _ _ (fun hh=>Nat.not_lt_of_ge hx (h _ hh))

def betaModM (c i:M) := S (timesM (S i) c)
def betaReadM (b c i:M) := remM b (betaModM c i)

theorem betaSound (b c idx out : Term) (e : E)
    (hb : 11∉b.vars) (hc : 11∉c.vars) (hi : 11∉idx.vars) (ho : 11∉out.vars)
    (h : H e (betaForm b c idx out)) :
    betaReadM (V e b) (V e c) (V e idx)=V e out := by
  unfold betaForm at h
  obtain ⟨bound,hex⟩:=(andH _ _ _).mp h
  let m:=Term.add (.num 1) (.mul (.add idx (.num 1)) c)
  have fm : 11∉m.vars := by simp [m,Term.vars,Term.num,hc,hi]
  have fb : 11∉(Term.succ b).vars := hb
  obtain ⟨q,_,eq⟩:=(bExH 11 (.succ b) _ e fb).mp hex
  have et : V e m=betaModM (V e c) (V e idx) := by
    simp only [m,termValueM,valueNum]
    change S Z ⊕ₚ timesM (V e idx ⊕ₚ S Z) (V e c)=S (timesM (S (V e idx)) (V e c))
    rw [addS,addZ,addComm (S Z),addS,addZ]
  change V e out<ₚ V e m at bound
  rw [et] at bound
  change V (e.update 11 q) b=timesM (V (e.update 11 q) (.var 11)) (V (e.update 11 q) m) ⊕ₚ V (e.update 11 q) out at eq
  rw [eval_update_of_not_mem _ _ _ _ hb,eval_update_of_not_mem _ _ _ _ fm,eval_update_of_not_mem _ _ _ _ ho,et] at eq
  change V e b=timesM q (betaModM (V e c) (V e idx)) ⊕ₚ V e out at eq
  exact remainderUnique _ _ _ _ (Equations.nz _) bound eq.symm

def RepresentsSound {n:Nat} (p:PR n) (c:(Fin n→Term)→Term→Form) : Prop :=
  ∀ ts out (env:E), H env (c ts out)→Aperture.PRA.eval p (fun i=>V env (ts i))=V env out

theorem betaRecSound {n : Nat} (base : PR n) (step : PR (n+2))
    (xs : Fin n→M) (N b c y : M)
    (start : betaReadM b c Z=Aperture.PRA.eval base xs)
    (advance : ∀ i,i<ₚ N→∃ u v, betaReadM b c i=u ∧ betaReadM b c (S i)=v ∧ Aperture.PRA.eval step (push u (push i xs))=v)
    (last : betaReadM b c N=y) :
    Aperture.PRA.eval (.recN base step) (push N xs)=y := by
  have inv : ∀ i:M,i≤ₚ N→betaReadM b c i=Aperture.PRA.eval (.recN base step) (push i xs) := by
    apply Model.induction (fun i=>i≤ₚ N→betaReadM b c i=Aperture.PRA.eval (.recN base step) (push i xs))
      (by
        unfold betaReadM betaModM remM timesM LEq
        pra_matrix
        apply Aperture.PRA.Term.call
        intro j
        exact Fin.cases Aperture.PRA.Term.arg (fun i=>Aperture.PRA.Term.par (xs i)) j)
    · intro _;rw [Equations.recZ];exact start
    · intro i ih hi
      have il : i<ₚ N:=hi
      obtain ⟨u,v,hu,hv,hs⟩:=advance i il
      rw [Equations.recS,← ih (leTrans (leStep _) hi),hu,hs]
      exact hv
  exact (inv N (leR _)).symm.trans last

#print axioms betaSound
#print axioms betaRecSound
end PALogic.PRRepresentation.Model

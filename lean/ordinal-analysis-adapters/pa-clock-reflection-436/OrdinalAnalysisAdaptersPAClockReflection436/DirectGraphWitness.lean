import OrdinalAnalysisAdaptersPAClockReflection436.DirectGraphTruth
import OrdinalAnalysisAdaptersPAClockReflection436.PredicateMacroSubst
import OrdinalAnalysisAdaptersPAClockReflection436.DirectGraphTemplate
import PASigmaReceiptModel436.ReceiptWitnessLaws
import PASigmaReceiptModel436.TermWitnessLaws

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 6000000
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
namespace L2Logic.DirectGraph
open Aperture.PRA Aperture.PRA.Packed Aperture.Code Aperture.Bridge
open L2Logic.PredicateMacro (Arg)
open scoped Aperture.PRA.Packed
variable {M:Type} [Aperture.PRA.Ops M] [Aperture.PRA.Model M]
def andG {n:Nat}(p q:GraphMacro n):GraphMacro n := .neg (.imp p (.neg q))
def exG {n:Nat}(p:GraphMacro (n+1)):GraphMacro n := .neg (.all (.neg p))
def oneG {n:Nat}(p:PR 1)(a b:Arg n):GraphMacro n := .graph p (fun _=>a) b
def twoG {n:Nat}(p:PR 2)(a b c:Arg n):GraphMacro n := .graph p (Fin.cases a (Fin.cases b Fin.elim0)) c
def threeG {n:Nat}(p:PR 3)(a b c d:Arg n):GraphMacro n := .graph p (Fin.cases a (Fin.cases b (Fin.cases c Fin.elim0))) d
def closeG : (n:Nat)→GraphMacro n→GraphMacro 0
  | 0,p=>p
  | n+1,p=>closeG n (.all p)
theorem holdsAnd {n:Nat}(p q:GraphMacro n)(v:Fin n→M):
    holds (andG p q) v ↔ holds p v ∧ holds q v := by
  classical
  simp [andG,holds]
theorem holdsEx {n:Nat}(p:GraphMacro (n+1))(v:Fin n→M):
    holds (exG p) v ↔ ∃ x,holds p (Fin.cases x v) := by
  classical
  simp [exG,holds]
theorem holdsOne {n:Nat}(p:PR 1)(a b:Arg n)(v:Fin n→M):
    holds (oneG p a b) v ↔ at1 p (a.val v)=b.val v := by
  simp only [oneG,holds,at1]
  apply iff_of_eq
  congr 2
  funext i
  exact Fin.cases rfl (fun j=>j.elim0) i
theorem holdsTwo {n:Nat}(p:PR 2)(a b c:Arg n)(v:Fin n→M):
    holds (twoG p a b c) v ↔ at2 p (a.val v) (b.val v)=c.val v := by
  simp only [twoG,holds,at2]
  apply iff_of_eq
  congr 2
  funext i
  refine Fin.cases ?_ (fun j=>Fin.cases ?_ (fun z=>z.elim0) j) i <;> rfl
theorem holdsThree {n:Nat}(p:PR 3)(a b c d:Arg n)(v:Fin n→M):
    holds (threeG p a b c d) v ↔ at3 p (a.val v) (b.val v) (c.val v)=d.val v := by
  simp only [threeG,holds,at3]
  apply iff_of_eq
  congr 2
  funext i
  refine Fin.cases ?_ (fun j=>Fin.cases ?_ (fun z=>Fin.cases ?_ (fun u=>u.elim0) z) j) i <;> rfl
theorem closeHolds (n:Nat)(p:GraphMacro n):
    holds (closeG n p) (Fin.elim0:Fin 0→M) ↔ ∀ v:Fin n→M,holds p v := by
  induction n with
  | zero=>
    constructor
    · intro h v;have e:v=Fin.elim0:=by funext i;exact i.elim0
      rw [e];exact h
    · intro h;exact h Fin.elim0
  | succ n ih=>
    rw [closeG,ih]
    constructor
    · intro h v
      have eq:Fin.cases (v 0) (fun i=>v i.succ)=v:=by funext i;refine Fin.cases ?_ (fun j=>?_) i <;> simp
      rw [←eq];exact h (fun i=>v i.succ) (v 0)
    · intro h v x;exact h (Fin.cases x v)
end L2Logic.DirectGraph

namespace PALogic.Spec.PA.NumericSyntax.SigmaReceipt.Model
open Aperture.PRA Aperture.PRA.Packed Aperture.Code Aperture.Bridge
open Aperture.Graded.ArrowFloor.Candidate Aperture.Graded.ArrowFloor.Model
open L2Logic.DirectGraph
open L2Logic.PredicateMacro (Arg)
open scoped Aperture.PRA.Packed
variable {M:Type} [Aperture.PRA.Ops M] [Aperture.PRA.Model M]
def rawDirect {n:Nat}(truth:Bool)(f e:Arg n):GraphMacro n :=
  exG (andG (oneG checkPR (.var 0) (.succ .zero))
    (andG (oneG (mode I) (.var 0) (if truth then .succ .zero else .zero))
      (andG (oneG (form I) (.var 0) f.up)
        (if truth then oneG (env I) (.var 0) e.up else oneG (.zero:PR 1) (.var 0) .zero))))
theorem rawDirectExact {n:Nat}(truth:Bool)(f e:Arg n)(v:Fin n→M):
    holds (rawDirect truth f e) v ↔ RawWitnessM truth (f.val v) (e.val v) := by
  unfold rawDirect RawWitnessM
  rw [holdsEx]
  apply exists_congr
  intro r
  simp only [holdsAnd,holdsOne,Arg.val,Fin.cases_zero,Arg.valUp]
  cases truth <;> simp [holdsOne,Arg.val,at1,Equations.zero,Arg.valUp,acceptedM,lit,show (O:M)=S Z from rfl]
def termDirect {n:Nat}(t e z:Arg n):GraphMacro n:=twoG termEvalPR t e z
def lookupDirect {n:Nat}(i e z:Arg n):GraphMacro n:=twoG wordGetDPR i e z
def updateDirect {n:Nat}(x v e out:Arg n):GraphMacro n:=threeG dynamicSetPR x v e out
#print axioms rawDirectExact
end PALogic.Spec.PA.NumericSyntax.SigmaReceipt.Model

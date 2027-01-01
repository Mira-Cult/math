import OrdinalAnalysisAdaptersGroundReaderFunctional436.FunctionalPositiveTests
import OrdinalAnalysisAdaptersPAClockReflection436.ModelBetaTrace
/-! The precise same primitive-recursive CRT codes used in the
arbitrary-PRA-model graph completeness theorem, now installed as
elementary terms. No external choice of beta receipts. -/
set_option autoImplicit false
set_option maxHeartbeats 5000000
namespace Ground.Elementary.Functional
open Aperture.Bridge Aperture.Code Aperture.Batch Aperture.PRA Aperture.PRA.Packed
open L2Logic.CodedOmega.Literal L2Logic.CodedOmega.Literal.L2Transfer.ArithLaws
open PALogic.Spec.TraceEncoding PALogic.PATrace
open scoped Aperture.PRA.Packed

def betaCTerm {Γ n} (p : PR (n+1)) (ts : Fin (n+1)→Term Γ .nat) : Term Γ .nat :=
  let N:=Term.app .succ (ts 0)
  let fact:=unary factorialCode N
  let total:=Term.prim (sumCode p) (Fin.cases N (fun j=>ts j.succ))
  bin timesPR fact (.app .succ total)

def betaBTerm {Γ n} (p : PR (n+1)) (ts : Fin (n+1)→Term Γ .nat) : Term Γ .nat :=
  Term.prim (crtCode p) (Fin.cases (.app .succ (ts 0)) (Fin.cases (betaCTerm p ts) (fun j=>ts j.succ)))

theorem betaCTermExact {Γ n} (p : PR (n+1)) (ts : Fin (n+1)→Term Γ .nat)
    (f : Nat→Nat) (ρ : DEnv Γ) :
    (betaCTerm p ts).den f ρ=betaC p ((ts 0).den f ρ) (fun j=>(ts j.succ).den f ρ) := by
  unfold betaCTerm betaC timesM at2 factorialM at1 sumM
  rw [bin_den,unary_den]
  change test timesPR _ _=_
  rfl

theorem betaBTermExact {Γ n} (p : PR (n+1)) (ts : Fin (n+1)→Term Γ .nat)
    (f : Nat→Nat) (ρ : DEnv Γ) :
    (betaBTerm p ts).den f ρ=betaB p ((ts 0).den f ρ) (fun j=>(ts j.succ).den f ρ) := by
  unfold betaBTerm betaB crtM
  change (crtCode p).eval _=(crtCode p).eval _
  congr
  funext j
  refine Fin.cases rfl (fun j=>Fin.cases (betaCTermExact p ts f ρ) (fun _=>rfl) j) j

theorem timesMNat (a b : Nat) : timesM a b=a*b := by
  induction a with
  | zero=>rw [Nat.zero_mul]; change timesM (Z:Nat) b=Z; exact timesMZero b
  | succ a ih=>
    change timesM (S a) b=(a+1)*b
    rw [timesMSucc,ih]
    change test (add (.proj 0) (.proj 1)) (a*b) b=_
    unfold test
    rw [runAdd,Nat.add_mul]
    change a*b+b=a*b+1*b
    rw [Nat.one_mul]

theorem leNat (a b : Nat) : LEq a b↔a≤b := by
  unfold LEq
  change test (sub (.proj 0) (.proj 1)) a b=0↔_
  unfold test
  rw [runSub]
  change a-b=0↔a≤b
  omega

theorem betaReadNat (b c i : Nat) : PALogic.PRRepresentation.Model.betaReadM b c i=b%(1+(i+1)*c) := by
  unfold PALogic.PRRepresentation.Model.betaReadM PALogic.PRRepresentation.Model.betaModM
  change test remainder b ((timesM (i+1) c)+1)=_
  rw [runRem,timesMNat]
  congr 1
  omega

theorem betaTermSlot {Γ n} (p : PR (n+1)) (ts : Fin (n+1)→Term Γ .nat)
    (f : Nat→Nat) (ρ : DEnv Γ) (i : Nat) (hi:i≤(ts 0).den f ρ) :
    betaSlot ((betaBTerm p ts).den f ρ) ((betaCTerm p ts).den f ρ) i
      (p.eval (cons i (fun j=>(ts j.succ).den f ρ))) := by
  rw [betaBTermExact,betaCTermExact,betaSlot_exact]
  have h:=betaTraceExact p ((ts 0).den f ρ) (fun j=>(ts j.succ).den f ρ) i ((leNat _ _).mpr hi)
  rw [betaReadNat] at h
  exact h.symm

#print axioms betaTermSlot
end Ground.Elementary.Functional

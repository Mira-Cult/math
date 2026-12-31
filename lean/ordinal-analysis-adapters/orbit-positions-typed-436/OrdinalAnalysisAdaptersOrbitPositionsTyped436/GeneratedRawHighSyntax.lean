import OrdinalAnalysisAdaptersOrbitPositionsTyped436.GeneratedDirectFields
import OrdinalAnalysisAdaptersOrbitPositionsTyped436.SelectedNodeHighRaw
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3000000
universe u
namespace NativeLongAsk.IterativeCollapseTerms
open IterativeCollapseTypes OrderPotential OrderFormation OrderGradedTyping NativeLazyReceipt
open NativeQuery.NativeSelectedSemantics
variable {g : Nat} {Δ : List Kind} {Γ : List Ty}

def rawHighBank (g : Nat) (b w : Term) : Term := .lam CN
  (rawChooseLazy W (rawEqZero (b.ren (·+1)) (.var 0)) (w.ren (·+1)) (zeroW (g:=g) (Δ:=[]) (Γ:=[])).term)
def rawHighInject (g : Nat) (b w : Term) : Term := rawRecord [.arr CN W,L] [rawHighBank g b w,rawLZero]
def rawHighCallback (g : Nat) (b h : Term) : Term := .lam W (.app (h.ren (·+1)) (rawHighInject g (b.ren (·+1)) (.var 0)))
def rawNodeHighFn (g : Nat) : Term := .lam CN (.lam (.arr PL L) (rawLHigh (.var 1) (rawHighCallback g (.var 1) (.var 0))))

theorem rawHighBankSub (g : Nat) (b w : Term) (σ : Nat→Term) : (rawHighBank g b w).sub σ=rawHighBank g (b.sub σ) (w.sub σ) := by
  unfold rawHighBank
  simp only [Term.sub,rawChooseSub,rawEqZeroSub,termSubLift,Term.upSub]
  rw [closedTmSub (zeroW (g:=g) (Δ:=[]) (Γ:=[]))]

theorem rawHighInjectSub (g : Nat) (b w : Term) (σ : Nat→Term) : (rawHighInject g b w).sub σ=rawHighInject g (b.sub σ) (w.sub σ) := by
  unfold rawHighInject
  simp only [rawRecordSub,List.map_cons,List.map_nil,rawHighBankSub]
  rfl

theorem rawHighCallbackSub (g : Nat) (b h : Term) (σ : Nat→Term) : (rawHighCallback g b h).sub σ=rawHighCallback g (b.sub σ) (h.sub σ) := by
  unfold rawHighCallback
  simp only [Term.sub,rawHighInjectSub,termSubLift,Term.upSub]

theorem rawNodeHighFnTerm : (nodeHighFn (g:=g) (Δ:=Δ) (Γ:=Γ)).term=rawNodeHighFn g := by
  unfold nodeHighFn rawNodeHighFn
  simp only [Tm.lam,nodeHighTerm,rawLHighTerm,nodeCallback,Tm.app,nodeInject,plPairTerm,nodeBankTerm,rawLZeroTerm,Tm.var,Tm.weak,Tm.rename]
  rfl


#print axioms rawNodeHighFnTerm
end NativeLongAsk.IterativeCollapseTerms

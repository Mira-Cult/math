import OrdinalAnalysisAdaptersOrbitPositionsTyped436.GeneratedSuccSubstitution
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3000000
namespace NativeLongAsk.IterativeCollapseTerms
open IterativeCollapseTypes OrderPotential OrderFormation OrderGradedTyping
open NativeQuery.NativeSelectedSemantics NativeLazyReceipt
variable {g : Nat} {Δ : List Kind} {Γ Γ' : List Ty}

theorem generatedLimitHandlerSub (s : Nat→Term)
    (v : Tm g Δ Γ ValidTy) (c : Tm g Δ Γ BeforeTy)
    (v' : Tm g Δ Γ' ValidTy) (c' : Tm g Δ Γ' BeforeTy)
    (hv : v.term.sub s=v'.term) (hc : c.term.sub s=c'.term) :
    (generatedLimitHandler v c).term.sub s=(generatedLimitHandler v' c').term := by
  unfold generatedLimitHandler
  simp only [Tm.lam,Term.sub]
  apply congrArg (fun t=>Term.lam CN (Term.lam (.arr CN CN) (Term.lam (.arr CN U) t)))
  apply nodePackageNaturality
  · simp only [weakenPrefix,Tm.weak,Tm.rename,termSubLift,hv]
  · simp only [weakenPrefix,Tm.weak,Tm.rename,termSubLift,hc]
  · rfl
  · simp only [rawJLimitTerm,rawJLimitSub,rawChildIndexTerm,rawChildIndexSub,rawChildTagTermOpen,rawChildTagSub,Tm.var,Tm.weak,Tm.rename,Tm.app,Term.sub,Term.upSub]
    rfl
  · simp only [rawLNumTerm,rawLNumSub,rawChildSeedTerm,rawChildSeedSub,rawChildTagTermOpen,rawChildTagSub,Tm.var,Tm.weak,Tm.rename,Tm.app,Term.sub,Term.upSub]
    rfl
  · rfl


end NativeLongAsk.IterativeCollapseTerms

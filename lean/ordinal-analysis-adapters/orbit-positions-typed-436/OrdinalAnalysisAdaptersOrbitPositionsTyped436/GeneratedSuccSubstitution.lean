import OrdinalAnalysisAdaptersOrbitPositionsTyped436.GeneratedLeafSubstitution
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3000000
namespace NativeLongAsk.IterativeCollapseTerms
open IterativeCollapseTypes OrderPotential OrderFormation OrderGradedTyping
open NativeQuery.NativeSelectedSemantics NativeLazyReceipt
variable {g : Nat} {Δ : List Kind} {Γ Γ' : List Ty}

theorem generatedSuccHandlerSub (s : Nat→Term)
    (v : Tm g Δ Γ ValidTy) (c : Tm g Δ Γ BeforeTy)
    (v' : Tm g Δ Γ' ValidTy) (c' : Tm g Δ Γ' BeforeTy)
    (hv : v.term.sub s=v'.term) (hc : c.term.sub s=c'.term) :
    (generatedSuccHandler v c).term.sub s=(generatedSuccHandler v' c').term := by
  unfold generatedSuccHandler
  simp only [Tm.lam,Term.sub]
  apply congrArg (fun t=>Term.lam CN (Term.lam U t))
  apply nodePackageNaturality
  · simp only [weakenPrefix,Tm.weak,Tm.rename,termSubLift,hv]
  · simp only [weakenPrefix,Tm.weak,Tm.rename,termSubLift,hc]
  · rfl
  · simp only [rawJSuccTerm,rawJSuccSub,rawChildIndexTerm,rawChildIndexSub,rawChildTagTermOpen,rawChildTagSub,Tm.var,Term.sub,Term.upSub]
    rfl
  · simp only [rawChildHighIdentityTerm,rawChildHighIdentitySub,Tm.var,Term.sub,Term.upSub]
  · rfl


end NativeLongAsk.IterativeCollapseTerms

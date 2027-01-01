import OrdinalAnalysisAdaptersOrbitPositionsTyped436.GeneratedPackageSubstitution
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3000000
set_option backward.isDefEq.respectTransparency false
namespace NativeLongAsk.IterativeCollapseTerms
open IterativeCollapseTypes OrderPotential OrderFormation OrderGradedTyping
open NativeQuery.NativeSelectedSemantics NativeLazyReceipt
open NativeLongAsk.ParametricPR.Typed
variable {g : Nat} {Δ : List Kind} {Γ Γ' : List Ty}

theorem dummyChildIndependent :
    (dummyChild (g:=g) (Δ:=Δ) (Γ:=Γ)).term=(dummyChild (g:=g) (Δ:=[]) (Γ:=[])).term := by
  unfold dummyChild dummyPackage Package.pack
  change Term.lam CN _ = Term.lam CN _
  apply congrArg (Term.lam CN)
  rw [uPackTerm,uPackTerm,rawRecordTerm,rawRecordTerm]
  simp only [Values.terms,Tm.lam,Tm.gen,Tm.var,cnTerm,rawJLeafTerm,Tm.weak,Tm.rename]

theorem dummyChildSub (s : Nat→Term) :
    (dummyChild (g:=g) (Δ:=Δ) (Γ:=Γ)).term.sub s = (dummyChild (g:=g) (Δ:=Δ) (Γ:=Γ')).term := by
  rw [dummyChildIndependent (g:=g) (Δ:=Δ) (Γ:=Γ),dummyChildIndependent (g:=g) (Δ:=Δ) (Γ:=Γ')]
  exact closedTmSub _ _

end NativeLongAsk.IterativeCollapseTerms

import OrdinalAnalysisAdaptersOrbitPositionsTyped436.RawPackageFields
import OrdinalAnalysisAdaptersOrbitPositionsTyped436.ClosedPureTerms
import OrdinalAnalysisAdaptersOrbitPositionsTyped436.SelectedCollapseHighTySub
import OrdinalAnalysisAdaptersOrbitPositionsTyped436.RawSelectedLAddition
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2000000
set_option linter.unusedSimpArgs false
namespace NativeLongAsk.IterativeCollapseTerms
open IterativeCollapseTypes OrderPotential OrderFormation OrderGradedTyping NativeLazyReceipt
open NativeQuery.NativeSelectedSemantics

def rawLiftHighAt (P A : Ty) (m : Term) : Term := .lam CN (.lam (.arr P L)
  (rawLHigh (.var 1) (.lam W (.app (.var 1) (rawWApplyAt P A (.var 0) (m.ren (·+3)))))))
def rawLiftFnAt (P A : Ty) (m : Term) : Term := .lam A
  (apps (.spec (rawPackageField P A (foldType P A) 4 (m.ren (·+1))) L)
    [rawLZero,rawSuccFn,rawNumFn,(rawLiftHighAt P A m).ren (·+1),.var 0])

variable {g : Nat} {Δ : List Kind} {Γ : List Ty} {P A : Ty}
theorem rawLiftPackageTerm (m : Tm g Δ Γ (M P A)) (hp : Graded g Δ P .star) (ha : Graded g Δ A .star) :
    (liftPackage m hp ha).term=rawLiftFnAt P A m.term := by
  unfold liftPackage rawLiftFnAt rawLiftHighAt packageFold
  simp only [Tm.lam,Tm.app,Tm.spec,castTerm,Tm.weak,Tm.rename,Tm.var,weakenPrefix,termRen_comp,rawLHighTerm,package_fold_raw,wApply,rawWApplyAt,apps,rawLZeroTerm,lSuccFn,lNumFn,Tm.lam,Tm.var,rawLSuccTerm,rawLNumTerm,rawSuccFn,rawNumFn,Tm.spec,castTerm,Tm.app]

theorem rawLiftHighAtSub (P A : Ty) (m : Term) (s : Nat→Term) :
    (rawLiftHighAt P A m).sub s=rawLiftHighAt P A (m.sub s) := by
  simp only [rawLiftHighAt,Term.sub,rawLHighSub,rawWApplySub,termSubRen,termRenSub,Term.upSub,termRen_comp,Term.ren]

theorem rawLiftFnAtSub (P A : Ty) (m : Term) (s : Nat→Term) :
    (rawLiftFnAt P A m).sub s=rawLiftFnAt P A (m.sub s) := by
  have h₀ (f : Nat→Term) : rawLZero.sub f=rawLZero:=closedTmSub (lZero (g:=0) (Δ:=[]) (Γ:=[])) f
  have h₁ (f : Nat→Term) : rawSuccFn.sub f=rawSuccFn:=closedTmSub (lSuccFn (g:=0) (Δ:=[]) (Γ:=[])) f
  have h₂ (f : Nat→Term) : rawNumFn.sub f=rawNumFn:=closedTmSub (lNumFn (g:=0) (Δ:=[]) (Γ:=[])) f
  simp only [rawLiftFnAt,Term.sub,appsSub,List.map_cons,List.map_nil,rawPackageFieldSub P A _ 4 _ _ (by decide),termSubLift,rawLiftHighAtSub,h₀,h₁,h₂];rfl

theorem closedLSub (s : Nat→Ty) : L.sub s=L := by
  simp only [L,Ty.sub,arrowsSub,List.map_cons,List.map_nil,closedCNSub,closedWSub,Ty.upSub]

theorem rawLAbstractTySub (body : Term) (s : Nat→Ty) :
    (rawLAbstract body).tySub s=rawLAbstract (body.tySub (Ty.upSub s)) := by
  unfold rawLAbstract LHandlers
  simp only [Term.tySub,lamsTySub,List.map_cons,List.map_nil,Ty.sub,closedCNSub,closedWSub,Ty.upSub]
  rfl

theorem lShiftTySub (t : Term) (s : Nat→Ty) : (lShift t).tySub (Ty.upSub s)=lShift (t.tySub s) := by
  unfold lShift
  rw [termTySubTermRen,termTySubLift]

theorem rawLBranchTySub (T : Ty) (f : Term) (s : Nat→Ty) :
    (rawLBranch T f).tySub (Ty.upSub s)=rawLBranch (T.sub (Ty.upSub s)) (f.tySub s) := by
  unfold rawLBranch lShift
  simp only [Term.tySub,termTySubTermRen,termTySubLift,appsTySub,List.map_cons,List.map_nil,Ty.sub,Ty.upSub]

theorem rawLHighTySub (b f : Term) (s : Nat→Ty) : (rawLHigh b f).tySub s=rawLHigh (b.tySub s) (f.tySub s) := by
  unfold rawLHigh
  rw [rawLAbstractTySub]
  simp only [Term.tySub,lShiftTySub,rawLBranchTySub,closedWSub]

theorem rawLZeroTySub (s : Nat→Ty) : rawLZero.tySub s=rawLZero := by
  unfold rawLZero;rw [rawLAbstractTySub];rfl

theorem rawLSuccTySub (x : Term) (s : Nat→Ty) : (rawLSucc x).tySub s=rawLSucc (x.tySub s) := by
  unfold rawLSucc;rw [rawLAbstractTySub];simp only [Term.tySub,lShiftTySub,appsTySub,List.map_cons,List.map_nil,Ty.sub,Ty.upSub]

theorem rawLNumTySub (x : Term) (s : Nat→Ty) : (rawLNum x).tySub s=rawLNum (x.tySub s) := by
  unfold rawLNum;rw [rawLAbstractTySub];simp only [Term.tySub,rawLBranchTySub,closedCNSub]

theorem rawLiftHighAtTySub (P A : Ty) (m : Term) (s : Nat→Ty) :
    (rawLiftHighAt P A m).tySub s=rawLiftHighAt (P.sub s) (A.sub s) (m.tySub s) := by
  simp only [rawLiftHighAt,Term.tySub,rawLHighTySub,rawWApplyTySub,termTySubTermRen,Ty.sub,closedLSub,closedWSub,closedCNSub]

theorem rawLiftFnAtTySub (P A : Ty) (m : Term) (s : Nat→Ty) :
    (rawLiftFnAt P A m).tySub s=rawLiftFnAt (P.sub s) (A.sub s) (m.tySub s) := by
  simp only [rawLiftFnAt,Term.tySub,appsTySub,List.map_cons,List.map_nil,rawPackageFieldTySub,foldTypeSub,closedLSub,rawLZeroTySub,
    rawSuccFn,rawNumFn,rawLSuccTySub,rawLNumTySub,Ty.sub,closedCNSub,rawLiftHighAtTySub,termTySubTermRen]

#print axioms rawLiftPackageTerm
#print axioms rawLiftFnAtSub
#print axioms rawLiftFnAtTySub
end NativeLongAsk.IterativeCollapseTerms

import OrdinalAnalysisAdaptersOrbitPositionsTyped436.SelectedCollapseFields
import OrdinalAnalysisAdaptersOrbitPositionsTyped436.IterativeTypeSubstitution
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1000000
set_option linter.unusedSimpArgs false
namespace NativeLongAsk.IterativeCollapseTerms
open IterativeCollapseTypes OrderPotential OrderFormation OrderGradedTyping NativeLazyReceipt
open NativeQuery.NativeSelectedSemantics

theorem matrixFieldsTySub (s : Nat→Ty) (P A : Ty) : (MFields P A).map (fun a=>a.sub s)=MFields (P.sub s) (A.sub s) := by
  have cn (f : Nat→Ty) : CN.sub f = CN := Ty.subClosed Ty.cnClosed (fun _ h=>by omega)
  have jc : Ty.ClosedAt 0 J := by simp [J,arrows,CN,Ty.ClosedAt]
  have j (f : Nat→Ty) : J.sub f=J := Ty.subClosed jc (fun _ h=>by omega)
  simp [MFields,Ty.sub,arrowsSub,cn,j,foldTypeSub]

theorem rawPackageFieldTySub (P A B : Ty) (i : Nat) (m : Term) (s : Nat→Ty) :
    (rawPackageField P A B i m).tySub s=rawPackageField (P.sub s) (A.sub s) (B.sub s) i (m.tySub s) := by
  unfold rawPackageField
  rw [rawProjectTySub,matrixFieldsTySub]

def lexShift (t : Term) : Term := ((t.tyRen (·+1)).tyRen (·+1)).ren (·+1)
def lexTypes (P A : Ty) : Nat→Ty := fun | 0=>A | 1=>P | i+2=>.var i

theorem lexShiftTySub (t : Term) (P A : Ty) : (lexShift t).tySub (lexTypes P A)=t.ren (·+1) := by
  unfold lexShift lexTypes
  rw [termTySubTermRen,termTySubRen,termTySubRen]
  simp only [termTySubId]

theorem lexShiftPlug (t m : Term) (P A : Ty) : ((lexShift t).tySub (lexTypes P A)).plug m=t := by
  rw [lexShiftTySub]
  unfold Term.plug
  rw [termSubRen]
  exact termSubId t

#print axioms matrixFieldsTySub
#print axioms lexShiftPlug
end NativeLongAsk.IterativeCollapseTerms

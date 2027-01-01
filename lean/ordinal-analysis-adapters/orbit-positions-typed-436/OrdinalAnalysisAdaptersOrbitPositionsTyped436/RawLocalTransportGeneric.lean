import OrdinalAnalysisAdaptersOrbitPositionsTyped436.RawPackageFields
import OrdinalAnalysisAdaptersOrbitPositionsTyped436.SelectedCollapseHighTySub
import OrdinalAnalysisAdaptersOrbitPositionsTyped436.SelectedCollapseTySub
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2000000
set_option linter.unusedSimpArgs false
namespace NativeLongAsk.IterativeCollapseTerms
open IterativeCollapseTypes OrderPotential OrderFormation OrderGradedTyping NativeLazyReceipt
open NativeQuery.NativeSelectedSemantics

def rawTransportCallbackAt (Ps As Pt At : Ty) (ms mt back b f : Term) : Term := .lam Pt
  (.app (f.ren (·+1)) (.app (rawPackageField Ps As (.arr As Ps) 2 (ms.ren (·+1)))
    (.app (.app (back.ren (·+1)) (b.ren (·+1)))
      (.app (.app (rawPackageField Pt At (arrows [CN,Pt] At) 1 (mt.ren (·+1))) (b.ren (·+1))) (.var 0)))))
def rawLocalHighAt (Ps As Pt At : Ty) (ms mt back : Term) : Term := .lam CN (.lam (.arr Ps At)
  (.app (.app (rawPackageField Pt At (arrows [CN,.arr Pt At] At) 3 (mt.ren (·+2))) (.var 1))
    (rawTransportCallbackAt Ps As Pt At (ms.ren (·+2)) (mt.ren (·+2)) (back.ren (·+2)) (.var 1) (.var 0))))
def rawLocalMapAt (Ps As Pt At : Ty) (ms mt back : Term) : Term := .lam As
  (apps (.spec (rawPackageField Ps As (foldType Ps As) 4 (ms.ren (·+1))) At)
    [rawPackageField Pt At At 8 (mt.ren (·+1)),rawPackageField Pt At (.arr At At) 7 (mt.ren (·+1)),
     rawPackageField Pt At (.arr (.arr CN At) At) 6 (mt.ren (·+1)),(rawLocalHighAt Ps As Pt At ms mt back).ren (·+1),.var 0])

variable {g : Nat} {Δ : List Kind} {Γ : List Ty} {Ps As Pt At : Ty}
theorem rawLocalHighGenericTerm (ms : Tm g Δ Γ (M Ps As)) (mt : Tm g Δ Γ (M Pt At)) (hs : Graded g Δ Ps .star) (ha : Graded g Δ As .star)
    (ht : Graded g Δ Pt .star) (hb : Graded g Δ At .star) (back : Tm g Δ Γ (arrows [CN,At] As)) :
    (localHigh ms mt hs ha ht hb back).term=rawLocalHighAt Ps As Pt At ms.term mt.term back.term := by
  unfold localHigh rawLocalHighAt rawTransportCallbackAt
  simp only [Tm.lam,Tm.app,weakenPrefix,Tm.weak,Tm.rename,Tm.var,termRen_comp,package_high_raw,package_vec_raw,package_extract_raw,Term.ren]

theorem rawLocalMapGenericTerm (ms : Tm g Δ Γ (M Ps As)) (mt : Tm g Δ Γ (M Pt At)) (hs : Graded g Δ Ps .star) (ha : Graded g Δ As .star)
    (ht : Graded g Δ Pt .star) (hb : Graded g Δ At .star) (back : Tm g Δ Γ (arrows [CN,At] As)) :
    (localMap ms mt hs ha ht hb back).term=rawLocalMapAt Ps As Pt At ms.term mt.term back.term := by
  unfold localMap rawLocalMapAt packageFold
  simp only [Tm.lam,Tm.app,Tm.spec,castTerm,Tm.weak,Tm.rename,Tm.var,rawLocalHighGenericTerm,package_fold_raw,package_zero_raw,package_succ_raw,package_num_raw,apps]

theorem rawTransportCallbackAtSub (Ps As Pt At : Ty) (ms mt b x f : Term) (s : Nat→Term) :
    (rawTransportCallbackAt Ps As Pt At ms mt b x f).sub s=rawTransportCallbackAt Ps As Pt At (ms.sub s) (mt.sub s) (b.sub s) (x.sub s) (f.sub s) := by
  simp only [rawTransportCallbackAt,Term.sub,rawPackageFieldSub Ps As _ 2 _ _ (by decide),rawPackageFieldSub Pt At _ 1 _ _ (by decide),termSubLift]
  rfl

theorem rawLocalHighAtSub (Ps As Pt At : Ty) (ms mt b : Term) (s : Nat→Term) :
    (rawLocalHighAt Ps As Pt At ms mt b).sub s=rawLocalHighAt Ps As Pt At (ms.sub s) (mt.sub s) (b.sub s) := by
  simp only [rawLocalHighAt,Term.sub,rawPackageFieldSub Pt At _ 3 _ _ (by decide),rawTransportCallbackAtSub,termSubRen,termRenSub,Term.upSub,termRen_comp]
  rfl

theorem rawLocalMapAtSub (Ps As Pt At : Ty) (ms mt b : Term) (s : Nat→Term) :
    (rawLocalMapAt Ps As Pt At ms mt b).sub s=rawLocalMapAt Ps As Pt At (ms.sub s) (mt.sub s) (b.sub s) := by
  simp only [rawLocalMapAt,Term.sub,appsSub,List.map_cons,List.map_nil,rawPackageFieldSub Ps As _ 4 _ _ (by decide),
    rawPackageFieldSub Pt At _ 8 _ _ (by decide),rawPackageFieldSub Pt At _ 7 _ _ (by decide),rawPackageFieldSub Pt At _ 6 _ _ (by decide),termSubLift,rawLocalHighAtSub]
  rfl

theorem rawTransportCallbackAtTySub (Ps As Pt At : Ty) (ms mt b x f : Term) (s : Nat→Ty) :
    (rawTransportCallbackAt Ps As Pt At ms mt b x f).tySub s=rawTransportCallbackAt (Ps.sub s) (As.sub s) (Pt.sub s) (At.sub s) (ms.tySub s) (mt.tySub s) (b.tySub s) (x.tySub s) (f.tySub s) := by
  simp only [rawTransportCallbackAt,Term.tySub,rawPackageFieldTySub,termTySubTermRen,Ty.sub,arrowsSub,closedCNSub,List.map_cons,List.map_nil]

theorem rawLocalHighAtTySub (Ps As Pt At : Ty) (ms mt b : Term) (s : Nat→Ty) :
    (rawLocalHighAt Ps As Pt At ms mt b).tySub s=rawLocalHighAt (Ps.sub s) (As.sub s) (Pt.sub s) (At.sub s) (ms.tySub s) (mt.tySub s) (b.tySub s) := by
  simp only [rawLocalHighAt,Term.tySub,rawPackageFieldTySub,rawTransportCallbackAtTySub,termTySubTermRen,Ty.sub,arrowsSub,closedCNSub,List.map_cons,List.map_nil]

theorem rawLocalMapAtTySub (Ps As Pt At : Ty) (ms mt b : Term) (s : Nat→Ty) :
    (rawLocalMapAt Ps As Pt At ms mt b).tySub s=rawLocalMapAt (Ps.sub s) (As.sub s) (Pt.sub s) (At.sub s) (ms.tySub s) (mt.tySub s) (b.tySub s) := by
  simp only [rawLocalMapAt,Term.tySub,appsTySub,List.map_cons,List.map_nil,rawPackageFieldTySub,rawLocalHighAtTySub,termTySubTermRen,Ty.sub,foldTypeSub,closedCNSub]

#print axioms rawLocalMapGenericTerm
#print axioms rawLocalMapAtSub
#print axioms rawLocalMapAtTySub
end NativeLongAsk.IterativeCollapseTerms

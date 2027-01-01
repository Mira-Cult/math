import OrdinalAnalysisAdaptersOrbitPositionsTyped436.RawLocalTransportGeneric
import OrdinalAnalysisAdaptersOrbitPositionsTyped436.RawNumericalTySub
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2500000
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSimpArgs false
namespace NativeLongAsk.IterativeCollapseTerms
open IterativeCollapseTypes OrderPotential OrderFormation OrderGradedTyping NativeLazyReceipt
open NativeQuery.NativeSelectedSemantics

def mapFields (As At : Ty) : List Ty := [.arr As At,.arr At As]
def rawMaps (As At : Ty) (f r : Term) : Term := rawRecord (mapFields As At) [f,r]
def rawForward (As At : Ty) (p : Term) : Term := rawProject (mapFields As At) (.arr As At) 1 p
def rawReverse (As At : Ty) (p : Term) : Term := rawProject (mapFields As At) (.arr At As) 0 p

def rawReverseLookup (As At : Ty) (low : Term) : Term := .lam CN (rawReverse As At (.app (low.ren (·+1)) (.var 0)))
def rawForwardLookup (As At : Ty) (low : Term) : Term := .lam CN (rawForward As At (.app (low.ren (·+1)) (.var 0)))
def rawLocalMapsAt (Ps As Pt At : Ty) (ms mt low : Term) : Term := rawMaps As At
  (rawLocalMapAt Ps As Pt At ms mt (rawReverseLookup As At low))
  (rawLocalMapAt Pt At Ps As mt ms (rawForwardLookup As At low))
def rawDefaultMapTable (Ps As Pt At : Ty) (ms mt : Term) : Term := .lam CN (rawMaps As At
  (.lam As (rawPackageField Pt At At 8 (mt.ren (·+2))))
  (.lam At (rawPackageField Ps As As 8 (ms.ren (·+2)))))
def rawExtendMapsAt (Ps As Pt At : Ty) (ms mt tag low : Term) : Term := .lam CN
  (rawChooseLazy (Maps As At) (rawEqZero (tag.ren (·+1)) (.var 0))
    (rawLocalMapsAt Ps As Pt At (ms.ren (·+1)) (mt.ren (·+1)) (low.ren (·+1))) (.app (low.ren (·+1)) (.var 0)))
def rawTransportLeaf (Ps As Pt At : Ty) (ms mt : Term) : Term := .lam CN
  (rawExtendMapsAt Ps As Pt At (ms.ren (·+1)) (mt.ren (·+1)) (.var 0)
    (rawDefaultMapTable Ps As Pt At (ms.ren (·+1)) (mt.ren (·+1))))
def rawTransportSucc (Ps As Pt At : Ty) (ms mt : Term) : Term := .lam CN (.lam (MapTable As At)
  (rawExtendMapsAt Ps As Pt At (ms.ren (·+2)) (mt.ren (·+2)) (.var 1) (.var 0)))
def rawTransportLimit (Ps As Pt At : Ty) (ms mt : Term) : Term := .lam CN (.lam (.arr CN CN) (.lam (.arr CN (MapTable As At))
  (rawExtendMapsAt Ps As Pt At (ms.ren (·+3)) (mt.ren (·+3)) (.var 2)
    (.lam CN (.app (.app (.var 1) (.app (.var 2) (.var 0))) (.var 0))))))
def rawTransportTable (Ps As Pt At : Ty) (tree ms mt : Term) : Term :=
  apps (.spec tree (MapTable As At)) [rawTransportLeaf Ps As Pt At ms mt,rawTransportSucc Ps As Pt At ms mt,rawTransportLimit Ps As Pt At ms mt]

variable {g : Nat} {Δ : List Kind} {Γ : List Ty} {Ps As Pt At : Ty}
theorem rawForwardTerm (p : Tm g Δ Γ (Maps As At)) (ha : Graded g Δ As .star) (hb : Graded g Δ At .star) :
    (getForward p ha hb).term=rawForward As At p.term := by exact rawProjectTerm p (.first _ _) (mapFieldsG ha hb)
theorem rawReverseTerm (p : Tm g Δ Γ (Maps As At)) (ha : Graded g Δ As .star) (hb : Graded g Δ At .star) :
    (getReverse p ha hb).term=rawReverse As At p.term := by exact rawProjectTerm p (.next (.first _ _)) (mapFieldsG ha hb)

theorem rawLocalMapsTerm (ms : Tm g Δ Γ (M Ps As)) (mt : Tm g Δ Γ (M Pt At))
    (hp : Graded g Δ Ps .star) (ha : Graded g Δ As .star) (hq : Graded g Δ Pt .star) (hb : Graded g Δ At .star)
    (low : Tm g Δ Γ (MapTable As At)) : (localMaps ms mt hp ha hq hb low).term=rawLocalMapsAt Ps As Pt At ms.term mt.term low.term := by
  unfold localMaps rawLocalMapsAt rawMaps mkMaps
  rw [rawRecordTerm]
  simp only [Values.terms]
  rw [rawLocalMapGenericTerm,rawLocalMapGenericTerm]
  simp only [rawReverseLookup,rawForwardLookup,Tm.lam,Tm.app,Tm.weak,Tm.rename,Tm.var,rawReverseTerm,rawForwardTerm]
  rfl

theorem termRenAsSub (t : Term) (r : Nat→Nat) : t.ren r=t.sub (fun i=>.var (r i)) := by
  have h:=termRenSub t Term.var r
  rw [termSubId] at h
  exact h

theorem rawPackageFieldRen (P A B : Ty) (i : Nat) (m : Term) (r : Nat→Nat) (h : i<12) :
    (rawPackageField P A B i m).ren r=rawPackageField P A B i (m.ren r) := by
  rw [termRenAsSub,rawPackageFieldSub _ _ _ _ _ _ h,←termRenAsSub]

theorem rawDefaultMapTableTerm (ms : Tm g Δ Γ (M Ps As)) (mt : Tm g Δ Γ (M Pt At))
    (hp : Graded g Δ Ps .star) (ha : Graded g Δ As .star) (hq : Graded g Δ Pt .star) (hb : Graded g Δ At .star) :
    (defaultMapTable ms mt hp ha hq hb).term=rawDefaultMapTable Ps As Pt At ms.term mt.term := by
  unfold defaultMapTable rawDefaultMapTable
  simp only [Tm.lam,rawMaps,mkMaps,rawRecordTerm,Values.terms,Tm.weak,Tm.rename,termRen_comp,package_zero_raw,rawPackageFieldRen Pt At _ 8 _ _ (by decide),rawPackageFieldRen Ps As _ 8 _ _ (by decide)]
  rfl

theorem rawExtendMapsAtTerm (ms : Tm g Δ Γ (M Ps As)) (mt : Tm g Δ Γ (M Pt At))
    (hp : Graded g Δ Ps .star) (ha : Graded g Δ As .star) (hq : Graded g Δ Pt .star) (hb : Graded g Δ At .star)
    (tag : Tm g Δ Γ CN) (low : Tm g Δ Γ (MapTable As At)) :
    (extendMapsAt ms mt hp ha hq hb tag low).term=rawExtendMapsAt Ps As Pt At ms.term mt.term tag.term low.term := by
  unfold extendMapsAt rawExtendMapsAt
  simp only [Tm.lam,chooseNumeral,chooseLazyTerm,rawLocalMapsTerm,Tm.app,Tm.weak,Tm.rename,Tm.var]
  rfl

theorem rawTransportTableTerm (tree : Tm g Δ Γ J) (ms : Tm g Δ Γ (M Ps As)) (mt : Tm g Δ Γ (M Pt At))
    (hp : Graded g Δ Ps .star) (ha : Graded g Δ As .star) (hq : Graded g Δ Pt .star) (hb : Graded g Δ At .star) :
    (transportTable tree ms mt hp ha hq hb).term=rawTransportTable Ps As Pt At tree.term ms.term mt.term := by
  unfold transportTable rawTransportTable rawTransportLeaf rawTransportSucc rawTransportLimit
  rw [jFoldTerm]
  simp only [Values.terms,Tm.spec,castTerm,Tm.lam,rawExtendMapsAtTerm,rawDefaultMapTableTerm,Tm.app,Tm.var,Tm.weak,Tm.rename,weakenPrefix,termRen_comp]

#print axioms rawTransportTableTerm
end NativeLongAsk.IterativeCollapseTerms

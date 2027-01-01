import OrdinalAnalysisAdaptersOrbitPositionsTyped436.RawTransportTableSub
import OrdinalAnalysisAdaptersOrbitPositionsTyped436.MutualMapRep
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3000000
namespace NativeLongAsk.IterativeCollapseTerms
open IterativeCollapseTypes NativeLazyReceipt NativeQuery.NativeSelectedSemantics

theorem rawLocalMapsConcrete (ms mt table : Term) :
    rawLocalMapsAt PL L PL L ms mt table=rawMutualMaps ms mt table := by
  unfold rawLocalMapsAt rawMutualMaps
  rfl

theorem rawExtendMapsRun (ms mt tag table k : Term) (a b : Nat) (ha : NumRep a tag) (hk : NumRep b k) :
    ∃ v,NumRep b v ∧ Value v ∧ Silent (.app (rawExtendMapsAt PL L PL L ms mt tag table) k)
      (if a=b then rawMutualMaps ms mt table else .app table v) := by
  obtain ⟨v,e,hv⟩:=hk
  refine ⟨v,⟨v,.refl _,hv⟩,hv.1,silentTrans (silentAppR e (.lam _ _)) ?_⟩
  unfold rawExtendMapsAt
  have q:=silentBeta CN (rawChooseLazy (Maps L L) (rawEqZero (tag.ren (·+1)) (.var 0))
    (rawLocalMapsAt PL L PL L (ms.ren (·+1)) (mt.ren (·+1)) (table.ren (·+1))) (.app (table.ren (·+1)) (.var 0))) hv.1
  unfold Term.plug at q
  simp only [rawChooseSub,rawEqZeroSub,rawLocalMapsAtSub,Term.sub,termSubRen,termSubId] at q
  rw [rawLocalMapsConcrete] at q
  refine silentTrans q ?_
  have h:=rawEqZeroRep tag v ha ⟨v,.refl _,hv⟩
  by_cases e:a=b
  · simp only [e,ite_true] at h ⊢
    exact rawChooseLazyRun _ _ _ _ h
  · simp only [e,ite_false] at h ⊢
    exact rawChooseLazyRun _ _ _ _ h

theorem rawTransportLeafRun (ms mt k v : Term) (he : Silent k v) (hv : Value v) :
    Silent (.app (rawTransportLeaf PL L PL L ms mt) k)
      (rawExtendMapsAt PL L PL L ms mt v (rawDefaultMapTable PL L PL L ms mt)) := by
  unfold rawTransportLeaf
  refine silentTrans (silentAppR he (.lam _ _)) ?_
  have e:=silentBeta CN (rawExtendMapsAt PL L PL L (ms.ren (·+1)) (mt.ren (·+1)) (.var 0)
    (rawDefaultMapTable PL L PL L (ms.ren (·+1)) (mt.ren (·+1)))) hv
  unfold Term.plug at e
  simp only [rawExtendMapsAtSub,rawDefaultMapTableSub,Term.sub,termSubRen,termSubId] at e
  exact e

theorem rawTransportSuccRun (ms mt k low v w : Term) (ke : Silent k v) (kv : Value v) (le : Silent low w) (lv : Value w) :
    Silent (.app (.app (rawTransportSucc PL L PL L ms mt) k) low) (rawExtendMapsAt PL L PL L ms mt v w) := by
  have e:=telescopePending [CN,MapTable L L] [k,low] [v,w]
    (rawExtendMapsAt PL L PL L (ms.ren (·+2)) (mt.ren (·+2)) (.var 1) (.var 0)) rfl
    (.cons ke kv (.cons le lv .nil))
  rw [rawExtendMapsAtSub,termSubRen,termSubRen] at e
  have eq : (fun i=>env [v,w].reverse (i+2))=Term.var:=rfl
  rw [eq,termSubId,termSubId] at e
  exact e

def rawTransportLow (cover children : Term) : Term := .lam CN
  (.app (.app (children.ren (·+1)) (.app (cover.ren (·+1)) (.var 0))) (.var 0))
theorem rawTransportLowApply (cover children k : Term) (hk : Value k) :
    Silent (.app (rawTransportLow cover children) k) (.app (.app children (.app cover k)) k) := by
  unfold rawTransportLow
  have e:=silentBeta CN (.app (.app (children.ren (·+1)) (.app (cover.ren (·+1)) (.var 0))) (.var 0)) hk
  unfold Term.plug at e
  simp only [Term.sub,termSubRen,termSubId] at e
  exact e

theorem rawTransportLimitRun (ms mt k c f v cv fv : Term) (ke : Silent k v) (kv : Value v)
    (ce : Silent c cv) (cvv : Value cv) (fe : Silent f fv) (fvv : Value fv) :
    Silent (.app (.app (.app (rawTransportLimit PL L PL L ms mt) k) c) f)
      (rawExtendMapsAt PL L PL L ms mt v (rawTransportLow cv fv)) := by
  have e:=telescopePending [CN,.arr CN CN,.arr CN (MapTable L L)] [k,c,f] [v,cv,fv]
    (rawExtendMapsAt PL L PL L (ms.ren (·+3)) (mt.ren (·+3)) (.var 2)
      (.lam CN (.app (.app (.var 1) (.app (.var 2) (.var 0))) (.var 0)))) rfl
    (.cons ke kv (.cons ce cvv (.cons fe fvv .nil)))
  rw [rawExtendMapsAtSub,termSubRen,termSubRen] at e
  have eq : (fun i=>env [v,cv,fv].reverse (i+3))=Term.var:=rfl
  rw [eq,termSubId,termSubId] at e
  exact e

#print axioms rawExtendMapsRun
#print axioms rawTransportLimitRun
end NativeLongAsk.IterativeCollapseTerms

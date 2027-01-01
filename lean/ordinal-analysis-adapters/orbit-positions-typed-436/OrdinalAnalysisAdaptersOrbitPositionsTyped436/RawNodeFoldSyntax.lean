import OrdinalAnalysisAdaptersOrbitPositionsTyped436.RawLocalizeHigh
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSimpArgs false
namespace NativeLongAsk.IterativeCollapseTerms
open IterativeCollapseTypes OrderPotential OrderFormation OrderGradedTyping NativeLazyReceipt
open NativeQuery.NativeSelectedSemantics

def rawNodeHighWrap (R : Ty) (child h : Term) : Term := .lam CN (.lam (.arr W R)
  (.app (.app (h.ren (·+2)) (.var 1))
    (rawLocalizeHigh R (.app (child.ren (·+2)) (.var 1)) (.var 1) (.var 0))))
def localFoldArgs (R : Ty) : List Ty := [R,.arr R R,.arr (.arr CN R) R,arrows [CN,.arr PL R] R,L]
def rawNodeFold (child : Term) : Term := .gen .star
  (lams (localFoldArgs (.var 0)) (apps (.spec (.var 0) (.var 0)) [.var 4,.var 3,.var 2,
    rawNodeHighWrap (.var 0) ((child.tyRen (·+1)).ren (·+5)) (.var 1)]))

theorem rawNodeHighWrapSub (R : Ty) (child h : Term) (s : Nat→Term) :
    (rawNodeHighWrap R child h).sub s=rawNodeHighWrap R (child.sub s) (h.sub s) := by
  simp only [rawNodeHighWrap,Term.sub,rawLocalizeHighSub,termSubRen,termRenSub,Term.upSub,termRen_comp,Term.ren]

theorem rawNodeHighWrapTySub (R : Ty) (child h : Term) (s : Nat→Ty) :
    (rawNodeHighWrap R child h).tySub s=rawNodeHighWrap (R.sub s) (child.tySub s) (h.tySub s) := by
  simp only [rawNodeHighWrap,Term.tySub,rawLocalizeHighTySub,termTySubTermRen,closedCNSub,closedWSub,Ty.sub]

theorem rawNodeFoldSub (child : Term) (s : Nat→Term) : (rawNodeFold child).sub s=rawNodeFold (child.sub s) := by
  unfold rawNodeFold
  simp only [Term.sub,lamsSub,appsSub,List.map_cons,List.map_nil,rawNodeHighWrapSub,localFoldArgs]
  have h : ((child.tyRen (·+1)).ren (·+5)).sub (liftEnv 5 (fun i=>(s i).tyRen (·+1)))=((child.sub s).tyRen (·+1)).ren (·+5) := by
    rw [shiftedSub,termTyRenSub]
  change Term.gen .star (lams (localFoldArgs (.var 0)) (apps (.spec (.var 0) (.var 0)) [.var 4,.var 3,.var 2,rawNodeHighWrap (.var 0) (((child.tyRen (·+1)).ren (·+5)).sub (liftEnv 5 (fun i=>(s i).tyRen (·+1)))) (.var 1)])) = _
  rw [h]
  rfl

theorem rawNodeHighWrapRun (R : Ty) (child h b f : Term) (hb : Value b) (hf : Value f) :
    Silent (.app (.app (rawNodeHighWrap R child h) b) f)
      (.app (.app h b) (rawLocalizeHigh R (.app child b) b f)) := by
  unfold rawNodeHighWrap
  have e:=telescopePending [CN,.arr W R] [b,f] [b,f]
    (.app (.app (h.ren (·+2)) (.var 1)) (rawLocalizeHigh R (.app (child.ren (·+2)) (.var 1)) (.var 1) (.var 0))) rfl
    (.cons (.refl _) hb (.cons (.refl _) hf .nil))
  simp only [Term.sub,rawLocalizeHighSub,termSubRen,termSubId,apps,lams,List.reverse_cons,List.reverse_nil,List.nil_append,env] at e
  have he : (fun i=>env ([f]++[b]) (i+2))=Term.var := by funext i; rfl
  rw [he,termSubId,termSubId] at e
  exact e

theorem rawNodeFoldRun (R : Ty) (child z s n h x zv sv nv hv xv : Term)
    (e : EvalFields [z,s,n,h,x] [zv,sv,nv,hv,xv]) :
    Silent (apps (.spec (rawNodeFold child) R) [z,s,n,h,x])
      (apps (.spec xv R) [zv,sv,nv,rawNodeHighWrap R child hv]) := by
  unfold rawNodeFold
  refine silentTrans (silentApps (silentTypeBeta .star _ R) _) ?_
  unfold Term.tyPlug
  have hL : L.sub (fun | 0=>R | i+1=>.var i)=L := by simp only [L,Ty.sub,arrowsSub,List.map_cons,List.map_nil,closedCNSub,closedWSub,Ty.upSub]
  have hPL : PL.sub (fun | 0=>R | i+1=>.var i)=PL := by simp only [PL,recordSub,List.map_cons,List.map_nil,Ty.sub,closedCNSub,closedWSub,hL]
  simp only [lamsTySub,appsTySub,List.map_cons,List.map_nil,Term.tySub,Ty.sub,arrowsSub,closedCNSub,localFoldArgs,hL,hPL,rawNodeHighWrapTySub,termTySubTermRen,termTySubRen,termTySubId]
  have q:=telescopePending (localFoldArgs R) [z,s,n,h,x] [zv,sv,nv,hv,xv]
    (apps (.spec (.var 0) R) [.var 4,.var 3,.var 2,rawNodeHighWrap R (child.ren (·+5)) (.var 1)]) rfl e
  simp only [appsSub,Term.sub,List.map_cons,List.map_nil,rawNodeHighWrapSub,termSubRen,termSubId] at q
  have he : (fun i=>env [zv,sv,nv,hv,xv].reverse (i+5))=Term.var := by funext i; rfl
  rw [he,termSubId] at q
  change Silent (apps (lams [R,.arr R R,.arr (.arr CN R) R,arrows [CN,.arr (PL.sub (fun | 0=>R | i+1=>.var i)) R] R,L.sub (fun | 0=>R | i+1=>.var i)] _) _) _
  rw [hL,hPL]
  exact q

#print axioms rawNodeFoldSub
#print axioms rawNodeFoldRun
end NativeLongAsk.IterativeCollapseTerms

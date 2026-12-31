import OrdinalAnalysisAdaptersOrbitPositionsTyped436.GeneratedFoldField
import OrdinalAnalysisAdaptersOrbitPositionsTyped436.SelectedCollapseFields
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 3000000
namespace NativeLongAsk.IterativeCollapseTerms
open IterativeCollapseTypes OrderFormation OrderGradedTyping NativeLazyReceipt
open NativeQuery.NativeSelectedSemantics

def rawTransportCallback (ms mt back b f : Term) : Term := .lam PL
    (.app (f.ren (·+1)) (.app (fieldAt (.arr L PL) 2 (ms.ren (·+1)))
      (.app (.app (back.ren (·+1)) (b.ren (·+1)))
        (.app (.app (fieldAt (arrows [CN,PL] L) 1 (mt.ren (·+1))) (b.ren (·+1))) (.var 0)))))
def rawLocalHigh (ms mt back : Term) : Term := .lam CN (.lam (.arr PL L)
    (.app (.app (fieldAt (arrows [CN,.arr PL L] L) 3 (mt.ren (·+2))) (.var 1))
      (rawTransportCallback (ms.ren (·+2)) (mt.ren (·+2)) (back.ren (·+2)) (.var 1) (.var 0))))

def rawLocalMap (ms mt back : Term) : Term := .lam L
    (apps (.spec (fieldAt (foldType PL L) 4 (ms.ren (·+1))) L)
      [fieldAt L 8 (mt.ren (·+1)),fieldAt (.arr L L) 7 (mt.ren (·+1)),
       fieldAt (.arr (.arr CN L) L) 6 (mt.ren (·+1)),
       (rawLocalHigh ms mt back).ren (·+1),.var 0])

variable {g : Nat} {Δ : List Kind} {Γ : List Ty}
/-- The concrete package specialization of the original source-side
local transport lambda. No independent mathematical map substituted. -/
theorem rawLocalHighTerm (ms mt : Tm g Δ Γ (M PL L)) (back : Tm g Δ Γ (arrows [CN,L] L)) :
    (localHigh ms mt (PLG _ _) (LG _ _) (PLG _ _) (LG _ _) back).term = rawLocalHigh ms.term mt.term back.term := by
  unfold localHigh rawLocalHigh rawTransportCallback
  simp only [Tm.lam,Tm.app,weakenPrefix,Tm.weak,Tm.rename,Tm.var,termRen_comp]
  rfl

theorem rawLocalMapTerm (ms mt : Tm g Δ Γ (M PL L)) (back : Tm g Δ Γ (arrows [CN,L] L)) :
    (localMap ms mt (PLG _ _) (LG _ _) (PLG _ _) (LG _ _) back).term = rawLocalMap ms.term mt.term back.term := by
  unfold localMap rawLocalMap packageFold
  simp only [Tm.lam,Tm.app,Tm.spec,castTerm,Tm.weak,Tm.rename,Tm.var,rawLocalHighTerm]
  rfl

theorem fieldAtSub (A : Ty) (i : Nat) (m : Term) (σ : Nat→Term) (h : i<12) :
    (fieldAt A i m).sub σ=fieldAt A i (m.sub σ) := rawPackageFieldSub _ _ _ _ _ _ h

theorem rawTransportCallbackSub (ms mt back b f : Term) (σ : Nat→Term) :
    (rawTransportCallback ms mt back b f).sub σ = rawTransportCallback (ms.sub σ) (mt.sub σ) (back.sub σ) (b.sub σ) (f.sub σ) := by
  unfold rawTransportCallback
  simp only [Term.sub,fieldAtSub _ 1 _ _ (by decide),fieldAtSub _ 2 _ _ (by decide),fieldAtSub _ 3 _ _ (by decide),fieldAtSub _ 4 _ _ (by decide),fieldAtSub _ 6 _ _ (by decide),fieldAtSub _ 7 _ _ (by decide),fieldAtSub _ 8 _ _ (by decide),termSubLift,Term.upSub]

theorem rawLocalHighRun (ms mt back b f v : Term) (hb : Silent b v) (hv : Value v) (hf : Value f) :
    Silent (.app (.app (rawLocalHigh ms mt back) b) f)
      (.app (.app (fieldAt (arrows [CN,.arr PL L] L) 3 mt) v) (rawTransportCallback ms mt back v f)) := by
  have h:=telescopePending [CN,.arr PL L] [b,f] [v,f]
    (.app (.app (fieldAt (arrows [CN,.arr PL L] L) 3 (mt.ren (·+2))) (.var 1))
      (rawTransportCallback (ms.ren (·+2)) (mt.ren (·+2)) (back.ren (·+2)) (.var 1) (.var 0))) rfl
    (.cons hb hv (.cons (.refl _) hf .nil))
  simp only [Term.sub,fieldAtSub _ 1 _ _ (by decide),fieldAtSub _ 2 _ _ (by decide),fieldAtSub _ 3 _ _ (by decide),fieldAtSub _ 4 _ _ (by decide),fieldAtSub _ 6 _ _ (by decide),fieldAtSub _ 7 _ _ (by decide),fieldAtSub _ 8 _ _ (by decide),rawTransportCallbackSub,termSubRen,termSubId] at h
  have he : (fun i=>env [v,f].reverse (i+2))=Term.var := rfl
  rw [he,termSubId,termSubId,termSubId] at h
  exact h

theorem rawTransportCallbackRun (ms mt back b f p : Term) (hp : Value p) :
    Silent (.app (rawTransportCallback ms mt back b f) p)
      (.app f (.app (fieldAt (.arr L PL) 2 ms) (.app (.app back b) (.app (.app (fieldAt (arrows [CN,PL] L) 1 mt) b) p)))) := by
  unfold rawTransportCallback
  have h:=silentBeta PL (.app (f.ren (·+1)) (.app (fieldAt (.arr L PL) 2 (ms.ren (·+1)))
      (.app (.app (back.ren (·+1)) (b.ren (·+1))) (.app (.app (fieldAt (arrows [CN,PL] L) 1 (mt.ren (·+1))) (b.ren (·+1))) (.var 0))))) hp
  unfold Term.plug at h
  simp only [Term.sub,fieldAtSub _ 1 _ _ (by decide),fieldAtSub _ 2 _ _ (by decide),fieldAtSub _ 3 _ _ (by decide),fieldAtSub _ 4 _ _ (by decide),fieldAtSub _ 6 _ _ (by decide),fieldAtSub _ 7 _ _ (by decide),fieldAtSub _ 8 _ _ (by decide),termSubRen,termSubId] at h
  exact h

theorem rawLocalMapRun (ms mt back x v : Term) (hx : Silent x v) (hv : Value v) :
    Silent (.app (rawLocalMap ms mt back) x)
      (apps (.spec (fieldAt (foldType PL L) 4 ms) L)
      [fieldAt L 8 mt,fieldAt (.arr L L) 7 mt,fieldAt (.arr (.arr CN L) L) 6 mt,rawLocalHigh ms mt back,v]) := by
  refine silentTrans (silentAppR hx (.lam _ _)) ?_
  unfold rawLocalMap
  have h:=silentBeta L (apps (.spec (fieldAt (foldType PL L) 4 (ms.ren (·+1))) L)
      [fieldAt L 8 (mt.ren (·+1)),fieldAt (.arr L L) 7 (mt.ren (·+1)),
       fieldAt (.arr (.arr CN L) L) 6 (mt.ren (·+1)),(rawLocalHigh ms mt back).ren (·+1),.var 0]) hv
  unfold Term.plug at h
  simp only [appsSub,Term.sub,List.map_cons,List.map_nil,fieldAtSub _ 1 _ _ (by decide),fieldAtSub _ 2 _ _ (by decide),fieldAtSub _ 3 _ _ (by decide),fieldAtSub _ 4 _ _ (by decide),fieldAtSub _ 6 _ _ (by decide),fieldAtSub _ 7 _ _ (by decide),fieldAtSub _ 8 _ _ (by decide),termSubRen,termSubId] at h
  exact h

#print axioms rawLocalHighTerm
#print axioms rawLocalMapTerm
#print axioms rawLocalHighRun
#print axioms rawLocalMapRun
end NativeLongAsk.IterativeCollapseTerms

import OrdinalAnalysisAdaptersOrbitPositionsTyped436.GeneratedRawHighSyntax
import OrdinalAnalysisAdaptersOrbitPositionsTyped436.SelectedNodeHighRaw
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3000000
universe u
namespace NativeLongAsk.IterativeCollapseTerms
open IterativeCollapseTypes OrderPotential OrderFormation OrderGradedTyping NativeLazyReceipt
open NativeQuery.NativeSelectedSemantics
variable {g : Nat} {Δ : List Kind} {Γ : List Ty}

theorem rawHighBankRun (g : Nat) (b w k : Term) (i : Nat) (hb : NumRep i b) (hk : NumRep i k) :
    Silent (.app (rawHighBank g b w) k) w := by
  obtain ⟨v,e,hv⟩:=hk
  refine silentTrans (silentAppR e (.lam _ _)) ?_
  unfold rawHighBank
  have he:=silentBeta CN (rawChooseLazy W (rawEqZero (b.ren (·+1)) (.var 0)) (w.ren (·+1)) (zeroW (g:=g) (Δ:=[]) (Γ:=[])).term) hv.1
  unfold Term.plug at he
  simp only [rawChooseSub,rawEqZeroSub,termSubRen,termSubId,Term.sub] at he
  have h0:=rawEqZeroRep b v hb ⟨v,.refl _,hv⟩
  simp only [ite_true] at h0
  exact silentTrans he (rawChooseLazyRun W _ _ _ h0)

theorem rawHighBankRead (g : Nat) (b w : Term) : Silent (Abstract.rawBank (rawHighInject g b w)) (rawHighBank g b w) :=
  rawProjectEval [.arr CN W,L] (.arr CN W) 1 _ _ rfl (by simp)
    (.cons (.refl _) (.lam _ _) (.cons (.refl _) (.gen _ _) .nil))

theorem rawHighCallbackRun (g : Nat) (b h w : Term) (hw : Value w) :
    Silent (.app (rawHighCallback g b h) w) (.app h (rawHighInject g b w)) := by
  unfold rawHighCallback
  have e:=silentBeta W (.app (h.ren (·+1)) (rawHighInject g (b.ren (·+1)) (.var 0))) hw
  unfold Term.plug at e
  simp only [Term.sub,rawHighInjectSub,termSubRen,termSubId] at e
  exact e

namespace Abstract
variable {I : Type u} {lt : I→I→Prop} (wf : WellFounded lt) (sys : RawOccurrences I lt g) [DecidableEq I] [DecidableRel lt]

theorem rawHighInjectRep {b : I} (o : sys.Occ) (h : lt b (sys.tag o)) (k w : Term)
    (t : ClassTree wf b) (hk : NumRep (sys.label b) k) (hw : SGlobal wf sys b t w) :
    SLocal wf sys b o t (rawHighInject g k w) := by
  rw [sglobalEq wf sys] at hw
  obtain ⟨v,e,hv,hr⟩:=hw
  have ne : sys.tag o≠b := by intro e; subst b; exact wf.irrefl.irrefl _ h
  rw [slocalEq wf sys]
  refine ⟨_,.refl _,.gen _ _,?_⟩
  simp only [ne,ite_false,h,dite_true]
  intro j hj
  let c:=sys.child o b h j hj
  apply slocalPrefix wf sys b c t (rawWApplyPrefix (silentAppL (rawHighBankRead g k w) j))
  apply slocalPrefix wf sys b c t (rawWApplyPrefix (rawHighBankRun g k w j (sys.label b) hk hj))
  exact slocalPrefix wf sys b c t (rawWApplyPrefix e) (hr c (sys.childContains o b h j hj))

theorem rawNodeHighRep {a b : I} (hba : lt b a) (o : sys.Occ) (hbo : lt b (sys.tag o))
    (t : ClassTree wf b→ClassTree wf a) (k f : Term) (hk : NumRep (sys.label b) k) (hf : Value f)
    (hr : ∀ u p,SLocal wf sys b o u p→STree wf sys a (t u) (.app f p)) :
    STree wf sys a (ClassTree.high wf hba t) (.app (.app (rawNodeHighFn g) k) f) := by
  obtain ⟨v,e,hv⟩:=hk
  have ev:=telescopePending [CN,.arr PL L] [k,f] [v,f] (rawLHigh (.var 1) (rawHighCallback g (.var 1) (.var 0))) rfl
    (.cons e hv.1 (.cons (.refl _) hf .nil))
  rw [rawLHighSub,rawHighCallbackSub] at ev
  change Silent (.app (.app (rawNodeHighFn g) k) f) (rawLHigh v (rawHighCallback g v f)) at ev
  apply streePrefix wf sys a _ ev
  apply srepHigh wf sys hba t v (rawHighCallback g v f) ⟨v,.refl _,hv⟩
  intro u w hw
  obtain ⟨z,he,hz,hh⟩:=(sglobalEq wf sys b u w).mp hw
  refine streePrefix wf sys a _ (silentAppR he (.lam _ _)) ?_
  refine streePrefix wf sys a _ (rawHighCallbackRun g v f z hz) ?_
  exact hr u _ (rawHighInjectRep wf sys o hbo v z u ⟨v,.refl _,hv⟩ ((sglobalEq wf sys b u z).mpr ⟨z,.refl _,hz,hh⟩))

#print axioms rawNodeHighRep
end Abstract

theorem nodeHighField (valid : Tm g Δ Γ ValidTy) (before : Tm g Δ Γ BeforeTy)
    (tag : Tm g Δ Γ CN) (root : Tm g Δ Γ J) (seed : Tm g Δ Γ L) (child : Tm g Δ Γ ChildTy)
    (σ : Nat→Term) (hv : Value (tag.term.sub σ)) :
    Silent (rawProject (MFields PL L) (arrows [CN,.arr PL L] L) 3 (nodePayload valid before tag root seed child σ)) (rawNodeHighFn g) := by
  unfold nodePayload
  rw [nodeFieldsRaw,rawRecordSub]
  let xs := ((nodeFields valid before tag root seed child).values.terms).map (fun t=>t.sub σ)
  have e:=rawProjectEval (MFields PL L) (arrows [CN,.arr PL L] L) 3 xs xs rfl (by decide) (nodeFieldsEvaluated valid before tag root seed child σ hv)
  change Silent _ ((nodeHighFn (g:=g) (Δ:=Δ) (Γ:=Γ)).term.sub σ) at e
  rw [rawNodeHighFnTerm] at e
  have he : (rawNodeHighFn g).sub σ=rawNodeHighFn g:=by simpa only [rawNodeHighFnTerm] using closedTmSub (nodeHighFn (g:=g) (Δ:=[]) (Γ:=[])) σ
  rw [he] at e
  exact e

#print axioms nodeHighField
end NativeLongAsk.IterativeCollapseTerms

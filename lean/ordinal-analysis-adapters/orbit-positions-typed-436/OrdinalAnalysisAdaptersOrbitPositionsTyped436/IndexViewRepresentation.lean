import OrdinalAnalysisAdaptersOrbitPositionsTyped436.DecoratedCoherence
import OrdinalAnalysisAdaptersOrbitPositionsTyped436.SelectedNumeralTransport
import OrdinalAnalysisAdaptersOrbitPositionsTyped436.SelectedRecordFields
import OrdinalAnalysisAdaptersOrbitPositionsTyped436.RawPrependSemantics
import OrdinalAnalysisAdaptersOrbitPositionsBuchholz436.GeneralRawExact
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option linter.unusedSimpArgs false
namespace NativeLongAsk.IterativeCollapseTerms
open NativeLazyReceipt NativeQuery.NativeSelectedSemantics
open NativeLongAsk.ParametricPR.Typed
open NativeLongAsk.OrderSemantic.OrbitPosition
open OrderPotential OrderFormation OrderGradedTyping IterativeCollapseTypes
open Aperture.Bridge Aperture.Code
variable {g : Nat} {Δ : List Kind} {Γ : List Ty}

def IndexViewRep {I : Index} (C : CoherentTags I) (P : PRIndexPresentation I) (q : Nat→Nat→Nat)
    (v : IndexView g Δ Γ) : Prop :=
  NumRep I.bottom v.bottom.term ∧ NumRep I.top v.top.term ∧
  MaskRep (unary P.valid) v.mask.term ∧ CmpRep (test P.cmp) v.cmp.term ∧
  IndexTreeRep C q g v.lookup.term

theorem cmpRepPrefix {f : Nat→Nat→Nat} {t u : Term} (h : Silent t u) (r : CmpRep f u) : CmpRep f t := by
  intro a b x y hx hy
  exact numRepPrefix (silentAppL (silentAppL h x) y) (r a b x y hx hy)
theorem cmpRepAfter {f : Nat→Nat→Nat} {t u : Term} (h : Silent t u) (r : CmpRep f t) : CmpRep f u := by
  intro a b x y hx hy
  exact numRepAfter (silentAppL (silentAppL h x) y) (r a b x y hx hy)
theorem cmpRepValue {f : Nat→Nat→Nat} {t : Term} (r : CmpRep f t) :
    ∃ v,Silent t v ∧ Value v ∧ CmpRep f v := by
  obtain ⟨z,hz,rz⟩:=r 0 0 _ _ (canonicalNumRep 0) (canonicalNumRep 0)
  obtain ⟨A,b,v,hfun,harg,vv,hbody⟩:=silentAppToValue hz rz.1 _ _ rfl
  obtain ⟨B,c,u,hf,hu,vu,hr⟩:=silentAppToValue hfun (.lam A b) _ _ rfl
  exact ⟨_,hf,.lam _ _,cmpRepAfter hf r⟩

theorem indexTreeRepPrefix {I : Index} {C : CoherentTags I} {q : Nat→Nat→Nat} {g : Nat} {t u : Term}
    (h : Silent t u) (r : IndexTreeRep C q g u) : IndexTreeRep C q g t := by
  intro n hn x hx
  obtain ⟨d,hd,hr⟩:=r n hn x hx
  exact ⟨d,hd,JRep.prefix (silentAppL h x) hr⟩
theorem indexTreeRepAfter {I : Index} {C : CoherentTags I} {q : Nat→Nat→Nat} {g : Nat} {t u : Term}
    (h : Silent t u) (r : IndexTreeRep C q g t) : IndexTreeRep C q g u := by
  intro n hn x hx
  obtain ⟨d,hd,hr⟩:=r n hn x hx
  exact ⟨d,hd,hr.after (silentAppL h x)⟩
theorem indexTreeRepValue {I : Index} {C : CoherentTags I} {q : Nat→Nat→Nat} {g : Nat} {t : Term}
    (r : IndexTreeRep C q g t) : ∃ v,Silent t v ∧ Value v ∧ IndexTreeRep C q g v := by
  obtain ⟨d,hd,z,hz,vz,rz⟩:=r I.bottom C.bottomValid _ (canonicalNumRep I.bottom)
  obtain ⟨A,b,u,hf,hu,vu,hr⟩:=silentAppToValue hz vz _ _ rfl
  exact ⟨_,hf,.lam _ _,indexTreeRepAfter hf r⟩

theorem indexPackTerm (v : IndexView g Δ Γ) :
    v.pack.term=rawRecord IndexFields [v.bottom.term,v.top.term,v.mask.term,v.cmp.term,v.lookup.term] :=
  rawRecordTerm (.cons v.bottom (.cons v.top (.cons v.mask (.cons v.cmp (.cons v.lookup .nil))))) (indexFieldsG _ _)

theorem indexUnpackBottom (t : Tm g Δ Γ IndexTy) :
    (IndexView.unpack t).bottom.term=rawProject IndexFields CN 4 t.term :=
  rawProjectTerm t (.first CN [CN,VTy,CTy,IndexFn]) (indexFieldsG _ _)
theorem indexUnpackTop (t : Tm g Δ Γ IndexTy) :
    (IndexView.unpack t).top.term=rawProject IndexFields CN 3 t.term :=
  rawProjectTerm t (.next (.first CN [VTy,CTy,IndexFn])) (indexFieldsG _ _)
theorem indexUnpackMask (t : Tm g Δ Γ IndexTy) :
    (IndexView.unpack t).mask.term=rawProject IndexFields VTy 2 t.term :=
  rawProjectTerm t (.next (.next (.first VTy [CTy,IndexFn]))) (indexFieldsG _ _)
theorem indexUnpackCmp (t : Tm g Δ Γ IndexTy) :
    (IndexView.unpack t).cmp.term=rawProject IndexFields CTy 1 t.term :=
  rawProjectTerm t (.next (.next (.next (.first CTy [IndexFn])))) (indexFieldsG _ _)
theorem indexUnpackLookup (t : Tm g Δ Γ IndexTy) :
    (IndexView.unpack t).lookup.term=rawProject IndexFields IndexFn 0 t.term :=
  rawProjectTerm t (.next (.next (.next (.next (.first IndexFn []))))) (indexFieldsG _ _)

/-- Actual selected unpacking of the packed index preserves every field,
even when the input field expression is pending computation. -/
theorem indexUnpackPackRep {I : Index} (C : CoherentTags I) (P : PRIndexPresentation I) (q : Nat→Nat→Nat)
    (v : IndexView g Δ Γ) (r : IndexViewRep C P q v) :
    IndexViewRep C P q (IndexView.unpack v.pack) := by
  obtain ⟨⟨a,ha,ra⟩,⟨b,hb,rb⟩,rm,rc,rl⟩:=r
  obtain ⟨m,hm,vm,rm'⟩:=maskRepValue rm
  obtain ⟨c,hc,vc,rc'⟩:=cmpRepValue rc
  obtain ⟨l,hl,vl,rl'⟩:=indexTreeRepValue rl
  let xs:List Term:=[v.bottom.term,v.top.term,v.mask.term,v.cmp.term,v.lookup.term]
  let ys:List Term:=[a,b,m,c,l]
  have ev : EvalFields xs ys:=.cons ha ra.1 (.cons hb rb.1 (.cons hm vm (.cons hc vc (.cons hl vl .nil))))
  have hpj (A : Ty) (j : Nat) := rawProjectEval IndexFields A j xs ys rfl (by simp [IndexFields]) ev
  refine ⟨?_,?_,?_,?_,?_⟩
  · rw [indexUnpackBottom,indexPackTerm]
    exact numRepPrefix (hpj CN 4) ⟨a,.refl _,ra⟩
  · rw [indexUnpackTop,indexPackTerm]
    exact numRepPrefix (hpj CN 3) ⟨b,.refl _,rb⟩
  · rw [indexUnpackMask,indexPackTerm]
    exact maskRepPrefix (hpj VTy 2) rm'
  · rw [indexUnpackCmp,indexPackTerm]
    exact cmpRepPrefix (hpj CTy 1) rc'
  · rw [indexUnpackLookup,indexPackTerm]
    exact indexTreeRepPrefix (hpj IndexFn 0) rl'

#print axioms indexUnpackPackRep
end NativeLongAsk.IterativeCollapseTerms

import OrdinalAnalysisAdaptersOrbitPositionsTyped436.RawLiftSyntax
import OrdinalAnalysisAdaptersOrbitPositionsTyped436.LocalFoldContract
import OrdinalAnalysisAdaptersOrbitPositionsTyped436.SelectedCollapseHighRep
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2500000
set_option linter.unusedSimpArgs false
universe u
namespace NativeLongAsk.IterativeCollapseTerms
open IterativeCollapseTypes OrderPotential OrderFormation OrderGradedTyping NativeLazyReceipt
open NativeQuery.NativeSelectedSemantics

def rawLiftAt (_g : Nat) (m : Term) : Term := rawLiftFnAt PL L m

def liftInputCallback (m f : Term) : Term := .lam W (.app (f.ren (·+1)) (rawWApplyAt PL L (.var 0) (m.ren (·+1))))
theorem liftInputCallbackRun (m f w : Term) (hw : Value w) :
    Silent (.app (liftInputCallback m f) w) (.app f (Abstract.rawWApply w m)) := by
  unfold liftInputCallback
  have e:=silentBeta W (.app (f.ren (·+1)) (rawWApplyAt PL L (.var 0) (m.ren (·+1)))) hw
  unfold Term.plug at e
  simp only [Term.sub,rawWApplySub,termSubRen,termSubId] at e
  exact e

theorem rawLiftHighRun (m b f : Term) (hb : Value b) (hf : Value f) :
    Silent (.app (.app (rawLiftHighAt PL L m) b) f) (rawLHigh b (liftInputCallback m f)) := by
  unfold rawLiftHighAt liftInputCallback
  have e:=telescopePending [CN,.arr PL L] [b,f] [b,f]
    (rawLHigh (.var 1) (.lam W (.app (.var 1) (rawWApplyAt PL L (.var 0) (m.ren (·+3)))))) rfl
    (.cons (.refl _) hb (.cons (.refl _) hf .nil))
  simp only [rawLHighSub,Term.sub,rawWApplySub,termSubRen,termSubId,Term.upSub,termRen_comp,apps,lams,List.reverse_cons,List.reverse_nil,List.nil_append,List.cons_append,env] at e
  rw [←termRenSub m Term.var,termSubId] at e
  exact e

theorem rawLiftFnRun (m x v : Term) (hx : Silent x v) (hv : Value v) :
    Silent (.app (rawLiftFnAt PL L m) x) (apps (.spec (fieldAt (foldType PL L) 4 m) L)
      [rawLZero,rawSuccFn,rawNumFn,rawLiftHighAt PL L m,v]) := by
  refine silentTrans (silentAppR hx (.lam _ _)) ?_
  unfold rawLiftFnAt
  have e:=silentBeta L (apps (.spec (rawPackageField PL L (foldType PL L) 4 (m.ren (·+1))) L)
    [rawLZero,rawSuccFn,rawNumFn,(rawLiftHighAt PL L m).ren (·+1),.var 0]) hv
  have z : rawLZero.sub (pop v)=rawLZero:=closedTmSub (lZero (g:=0) (Δ:=[]) (Γ:=[])) _
  have s : rawSuccFn.sub (pop v)=rawSuccFn:=closedTmSub (lSuccFn (g:=0) (Δ:=[]) (Γ:=[])) _
  have n : rawNumFn.sub (pop v)=rawNumFn:=closedTmSub (lNumFn (g:=0) (Δ:=[]) (Γ:=[])) _
  unfold Term.plug at e
  simp only [appsSub,Term.sub,List.map_cons,List.map_nil,rawPackageFieldSub PL L _ 4 _ _ (by decide),termSubRen,termSubId,z,s,n] at e
  exact e

namespace Abstract
variable {I : Type u} {lt : I→I→Prop} (wf : WellFounded lt) {g : Nat} (sys : RawOccurrences I lt g)
variable [DecidableEq I] [DecidableRel lt]

def LiftPackageAt (j : I) : Prop := ∀ o,sys.contains o j→∀ t x,
  STree wf sys j t x→STree wf sys j t (.app (rawLiftAt g (sys.package o)) x)
def LiftPackageRep : Prop := ∀ j,LiftPackageAt wf sys j

def LocalFoldAt (j : I) : Prop := ∀ o,sys.contains o j→∀ (t : ClassTree wf j) x,STree wf sys j t x→∀ R (h : LAnswer wf sys j (fun c _=>SLocal wf sys c o) R),
  h.rep (t.unroll wf) (apps (.spec (fieldAt (foldType PL L) 4 (sys.package o)) R) (h.handlers wf sys ++ [x]))

def selectedLiftAnswer (trans : (∀ {a b c : I},lt a b→lt b c→lt a c)) (j : I) (o : sys.Occ) (ho : sys.contains o j) : LAnswer wf sys j (fun c _=>SLocal wf sys c o) L := {
  kind:=LG _ _
  zero:=rawLZero
  succ:=rawSuccFn
  num:=rawNumFn
  high:=rawLiftHighAt PL L (sys.package o)
  zeroV:=rawLZero
  succV:=rawSuccFn
  numV:=rawNumFn
  highV:=rawLiftHighAt PL L (sys.package o)
  zeroEval:=.refl _
  succEval:=.refl _
  numEval:=.refl _
  highEval:=.refl _
  zeroValue:=.gen _ _
  succValue:=.lam _ _
  numValue:=.lam _ _
  highValue:=.lam _ _
  rep:=fun t x=>STree wf sys j (ClassTree.roll wf t) x
  closePrefix:=fun e h=>streePrefix wf sys j _ e h
  zeroLaw:=srepZero wf sys j
  succLaw:=by
    intro t x h
    obtain ⟨v,e,hv,vr⟩:=(streeEq wf sys j _ _).mp h
    apply streePrefix wf sys j _ (silentAppR e (.lam _ _))
    have eb:=silentBeta L (rawLSucc (.var 0)) hv
    unfold Term.plug at eb
    simp only [rawLSuccSub,Term.sub] at eb
    apply streePrefix wf sys j _ eb
    have r:=srepSucc wf sys j (ClassTree.roll wf t) v ((streeEq wf sys j _ _).mpr ⟨v,.refl _,hv,vr⟩)
    simpa only [ClassTree.succ,ClassTree.unrollRoll] using r
  numLaw:=by
    intro t x hx hr
    have eb:=silentBeta (.arr CN L) (rawLNum (.var 0)) hx
    unfold Term.plug at eb
    simp only [rawLNumSub,Term.sub] at eb
    apply streePrefix wf sys j _ eb
    have r:=srepNum wf sys j (fun n=>ClassTree.roll wf (t n)) x hr
    simpa only [ClassTree.num,ClassTree.unrollRoll] using r
  highLaw:=by
    intro c f k x hk hx hr
    obtain ⟨v,e,hv⟩:=hk
    have kv:NumRep (sys.label c.val) v:=⟨v,.refl _,hv⟩
    apply streePrefix wf sys j _ (silentAppL (silentAppR e (.lam _ _)) x)
    apply streePrefix wf sys j _ (rawLiftHighRun _ v x hv.1 hx)
    have hc : sys.contains o c.val:=by
      rcases ho with eq|lt
      · exact .inr (by simpa [eq] using c.property)
      · exact .inr (trans c.property lt)
    have hm : ∀ t w,SGlobal wf sys c.val t w→STree wf sys j (ClassTree.roll wf (f t)) (.app (liftInputCallback (sys.package o) x) w) := by
      intro t w h
      obtain ⟨wv,we,wval,wr⟩:=(sglobalEq wf sys c.val t w).mp h
      apply streePrefix wf sys j _ (silentAppR we (.lam _ _))
      apply streePrefix wf sys j _ (liftInputCallbackRun _ x wv wval)
      exact hr t _ (wr o hc)
    have r:=srepHigh wf sys c.property (fun t=>ClassTree.roll wf (f t)) v (liftInputCallback (sys.package o) x) kv hm
    simpa only [ClassTree.high,ClassTree.unrollRoll] using r }

theorem liftAtOfLocalFold (trans : (∀ {a b c : I},lt a b→lt b c→lt a c)) (j : I) (F : LocalFoldAt wf sys j) : LiftPackageAt wf sys j := by
  intro o ho t x hx
  obtain ⟨v,e,hv,vr⟩:=(streeEq wf sys j t x).mp hx
  have r:STree wf sys j t v:=(streeEq wf sys j t v).mpr ⟨v,.refl _,hv,vr⟩
  unfold rawLiftAt
  apply streePrefix wf sys j t (rawLiftFnRun _ x v e hv)
  have result:=F o ho t v r L (selectedLiftAnswer wf sys trans j o ho)
  simpa only [selectedLiftAnswer,LAnswer.handlers,ClassTree.rollUnroll,List.cons_append,List.nil_append] using result

#print axioms liftAtOfLocalFold
end Abstract
end NativeLongAsk.IterativeCollapseTerms

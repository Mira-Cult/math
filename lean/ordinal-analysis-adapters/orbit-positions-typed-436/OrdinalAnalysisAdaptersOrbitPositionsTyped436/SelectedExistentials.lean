import OrdinalAnalysisAdaptersOrbitPositionsTyped436.IterativeExistentialReductions
import NativeSelectedSemantics
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2000000
namespace NativeLongAsk.IterativeCollapseTerms
open IterativeCollapseTypes OrderPotential OrderFormation OrderGradedTyping NativeLazyReceipt
open NativeQuery.NativeSelectedSemantics (silentTrans silentAppL silentSpec silentBeta silentTypeBeta)
variable {g : Nat} {Δ : List Kind} {Γ : List Ty} {P A R : Ty}

/-- Actual selected lexical unpacking, with a supplied package value.
This is the same two proper binders and local lambda as in W and U. -/
theorem lexicalSilent (b : Term) (p a : Ty) (m : Term) (hm : Value m) :
    Silent (.app (.spec (.spec (.gen .star (.gen .star (.lam (M (.var 1) (.var 0)) b))) p) a) m)
      (hiddenBody b p a m) := by
  refine silentTrans (silentAppL (silentSpec (silentTypeBeta .star _ p) a) m) ?_
  change Silent (.app (.spec (.gen .star (.lam _ _)) a) m) _
  refine silentTrans (silentAppL (silentTypeBeta .star _ a) m) ?_
  exact silentBeta _ _ hm

theorem wSilent (f : Tm g (.star::.star::Δ)
    (M (.var 1) (.var 0)::((Γ.map (fun a => a.ren (·+1))).map (fun a => a.ren (·+1)))) (.var 1))
    (m : Tm g Δ Γ (M P A)) (hp : Graded g Δ P .star) (ha : Graded g Δ A .star) (hm : Value m.term) :
    Silent (wApply (wAbstract f) m hp ha).term (hiddenBody f.term P A m.term) := by
  simp only [wApply,wAbstract,Tm.gen,Tm.lam,Tm.app,Tm.spec,castTerm]
  exact lexicalSilent _ _ _ _ hm

theorem receiverSilent (f : Tm g (.star::.star::Δ)
    (M (.var 1) (.var 0)::((Γ.map (fun a => a.ren (·+1))).map (fun a => a.ren (·+1)))) (R.ren (·+2)))
    (m : Tm g Δ Γ (M P A)) (hp : Graded g Δ P .star) (ha : Graded g Δ A .star) (hm : Value m.term) :
    Silent (receive (receiverAbs f) m hp ha).term (hiddenBody f.term P A m.term) := by
  simp only [receive,receiverAbs,Tm.gen,Tm.lam,Tm.app,Tm.spec,castTerm]
  exact lexicalSilent _ _ _ _ hm

theorem uSilent (m : Tm g Δ Γ (M P A)) (k : Tm g Δ Γ (receiver R))
    (hp : Graded g Δ P .star) (ha : Graded g Δ A .star) (hr : Graded g Δ R .star) (hk : Value k.term) :
    Silent (uUnpack (uPack m hp ha) k hr).term (receive k m hp ha).term := by
  have e : (uUnpack (uPack m hp ha) k hr).term = .app (.spec (uPack m hp ha).term R) k.term := by
    unfold uUnpack
    change Term.app (((uPack m hp ha).spec R hr).cast (uPlug R)).term k.term = _
    exact congrArg (fun t => Term.app t k.term) (castTerm ((uPack m hp ha).spec R hr) (uPlug R))
  rw [e,uPackTerm]
  refine silentTrans (silentAppL (silentTypeBeta .star _ R) k.term) ?_
  unfold Term.tyPlug
  simp only [Term.tySub,termTySubTermRen,termTySubRen,termTySubId]
  refine silentTrans (silentBeta _ _ hk) ?_
  unfold Term.plug
  simp only [Term.sub,termSubRen,termSubId]
  have hp' := Ty.plug_lift P R
  have ha' := Ty.plug_lift A R
  unfold Ty.plug at hp' ha'
  rw [hp',ha']
  simp only [receive,Tm.app,Tm.spec,castTerm]
  exact .refl _

#print axioms lexicalSilent
#print axioms wSilent
#print axioms receiverSilent
#print axioms uSilent
end NativeLongAsk.IterativeCollapseTerms

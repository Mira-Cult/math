import OrdinalAnalysisAdaptersOrbitPositionsTyped436.IterativeRecordReductions
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 3000000
namespace NativeLongAsk.IterativeCollapseTerms
open IterativeCollapseTypes OrderPotential OrderFormation OrderGradedTyping TypeConfluence
variable {g : Nat} {Δ : List Kind} {Γ : List Ty} {P A R : Ty}

def typePop (p : Ty) : Nat → Ty
  | 0 => p
  | i+1 => .var i

def hiddenBody (b : Term) (p a : Ty) (m : Term) : Term :=
  ((b.tySub (Ty.upSub (typePop p))).tyPlug a).plug m

theorem lexicalBeta (b : Term) (p a : Ty) (m : Term) :
    Red (.app (.spec (.spec (.gen .star (.gen .star (.lam (M (.var 1) (.var 0)) b))) p) a) m)
      (hiddenBody b p a m) := by
  refine (Red.appL ((typeBeta _ p).spec a) m).trans ?_
  change Red (.app (.spec (.gen .star (.lam _ _)) a) m) _
  refine (Red.appL (typeBeta _ a) m).trans ?_
  exact beta _ _ _

theorem wBeta (f : Tm g (.star::.star::Δ)
    (M (.var 1) (.var 0)::((Γ.map (fun a => a.ren (·+1))).map (fun a => a.ren (·+1)))) (.var 1))
    (m : Tm g Δ Γ (M P A)) (hp : Graded g Δ P .star) (ha : Graded g Δ A .star) :
    Red (wApply (wAbstract f) m hp ha).term (hiddenBody f.term P A m.term) := by
  simp only [wApply,wAbstract,Tm.gen,Tm.lam,Tm.app,Tm.spec,castTerm]
  exact lexicalBeta _ _ _ _

theorem receiverBeta (f : Tm g (.star::.star::Δ)
    (M (.var 1) (.var 0)::((Γ.map (fun a => a.ren (·+1))).map (fun a => a.ren (·+1)))) (R.ren (·+2)))
    (m : Tm g Δ Γ (M P A)) (hp : Graded g Δ P .star) (ha : Graded g Δ A .star) :
    Red (receive (receiverAbs f) m hp ha).term (hiddenBody f.term P A m.term) := by
  simp only [receive,receiverAbs,Tm.gen,Tm.lam,Tm.app,Tm.spec,castTerm]
  exact lexicalBeta _ _ _ _

theorem uPackTerm (m : Tm g Δ Γ (M P A)) (hp : Graded g Δ P .star) (ha : Graded g Δ A .star) :
    (uPack m hp ha).term = .gen .star (.lam (receiver (.var 0))
      (.app (.spec (.spec (.var 0) (P.ren (·+1))) (A.ren (·+1))) ((m.term.tyRen (·+1)).ren (·+1)))) := by
  simp only [uPack,Tm.gen,Tm.lam,receive,Tm.spec,castTerm,Tm.app,Tm.var,Tm.weak,Tm.rename,Tm.weakType]
  rfl

theorem uBeta (m : Tm g Δ Γ (M P A)) (k : Tm g Δ Γ (receiver R))
    (hp : Graded g Δ P .star) (ha : Graded g Δ A .star) (hr : Graded g Δ R .star) :
    Red (uUnpack (uPack m hp ha) k hr).term (receive k m hp ha).term := by
  have e : (uUnpack (uPack m hp ha) k hr).term = .app (.spec (uPack m hp ha).term R) k.term := by
    unfold uUnpack
    change Term.app (((uPack m hp ha).spec R hr).cast (uPlug R)).term k.term = _
    exact congrArg (fun t => Term.app t k.term) (castTerm ((uPack m hp ha).spec R hr) (uPlug R))
  rw [e,uPackTerm]
  refine (Red.appL (typeBeta _ R) k.term).trans ?_
  unfold Term.tyPlug
  simp only [Term.tySub,termTySubTermRen,termTySubRen,termTySubId]
  refine (beta _ _ k.term).trans ?_
  unfold Term.plug
  simp only [Term.sub,termSubRen,termSubId]
  have hp' := Ty.plug_lift P R
  have ha' := Ty.plug_lift A R
  unfold Ty.plug at hp' ha'
  rw [hp',ha']
  simp only [receive,Tm.app,Tm.spec,castTerm]
  exact .refl _

#print axioms wBeta
#print axioms receiverBeta
#print axioms uBeta
end NativeLongAsk.IterativeCollapseTerms

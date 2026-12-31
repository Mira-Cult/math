import OrdinalAnalysisAdaptersOrbitPositionsTyped436.ParametricCompilerSemantics
import OrdinalAnalysisAdaptersOrbitPositionsTyped436.ParametricCollapseCode
set_option autoImplicit false
namespace NativeLongAsk.ParametricPR.Typed
open OrderPotential OrderFormation OrderGradedTyping IterativeCollapseTerms
open NativeQuery.NativeSelectedSemantics
open NativeLongAsk NativeLazyReceipt
variable {g : Nat} {Δ : List Kind} {Γ : List Ty}

/-- Closed function abstractions over the two numerical arguments of the
already checked pure typed compiler. -/
def maskFn (p : Expr 1) (v : Tm g Δ Γ VTy) (c : Tm g Δ Γ CTy) : Tm g Δ Γ VTy :=
  Tm.lam (cnGraded _ _) (compile p (v.weak CN) (c.weak CN) (fun _=>Tm.var 0 rfl (cnGraded _ _)))

def cmpFn (p : Expr 2) (v : Tm g Δ Γ VTy) (c : Tm g Δ Γ CTy) : Tm g Δ Γ CTy :=
  Tm.lam (cnGraded _ _) (Tm.lam (cnGraded _ _)
    (compile p ((v.weak CN).weak CN) ((c.weak CN).weak CN)
      (Fin.cases (Tm.var 1 rfl (cnGraded _ _)) (fun _=>Tm.var 0 rfl (cnGraded _ _)))))

def rawMaskFn (p : Expr 1) (v c : Term) : Term :=
  .lam CN (rawCompile p (v.ren (·+1)) (c.ren (·+1)) (fun _=>.var 0))
def rawCmpFn (p : Expr 2) (v c : Term) : Term :=
  .lam CN (.lam CN (rawCompile p ((v.ren (·+1)).ren (·+1)) ((c.ren (·+1)).ren (·+1))
    (Fin.cases (.var 1) (fun _=>.var 0))))

theorem maskFnTerm (p : Expr 1) (v : Tm g Δ Γ VTy) (c : Tm g Δ Γ CTy) :
    (maskFn p v c).term=rawMaskFn p v.term c.term := by
  simp [maskFn,rawMaskFn,Tm.lam,compileTerm,Tm.weak,Tm.rename,Tm.var]

theorem cmpFnTerm (p : Expr 2) (v : Tm g Δ Γ VTy) (c : Tm g Δ Γ CTy) :
    (cmpFn p v c).term=rawCmpFn p v.term c.term := by
  unfold cmpFn rawCmpFn
  simp only [Tm.lam,compileTerm,Tm.weak,Tm.rename,Tm.var]
  congr 2
  apply congrArg (rawCompile p ((v.term.ren (·+1)).ren (·+1)) ((c.term.ren (·+1)).ren (·+1)))
  funext i; exact Fin.cases rfl (fun j=>Fin.cases rfl (fun q=>Fin.elim0 q) j) i

theorem rawMaskApply (p : Expr 1) (v c : Term) {t : Term} (ht : Value t) :
    Silent (.app (rawMaskFn p v c) t) (rawCompile p v c (fun _=>t)) := by
  have h := silentBeta CN (rawCompile p (v.ren (·+1)) (c.ren (·+1)) (fun _=>.var 0)) ht
  have e : (rawCompile p (v.ren (·+1)) (c.ren (·+1)) (fun _=>.var 0)).plug t =
      rawCompile p v c (fun _=>t) := by
    unfold Term.plug
    rw [rawCompileSub]
    change rawCompile p ((v.ren (·+1)).plug t) ((c.ren (·+1)).plug t) _ = _
    rw [plugLift,plugLift]
    rfl
  rw [e] at h
  exact h

theorem rawMaskFnRep (p : Expr 1) (v c : Term) (mv : Nat→Nat) (mc : Nat→Nat→Nat)
    (vr : MaskRep mv v) (cr : CmpRep mc c) :
    MaskRep (fun n=>eval p mv mc (fun _=>n)) (rawMaskFn p v c) := by
  intro n t h
  obtain ⟨u,hu,hnu⟩:=h
  have e:=silentAppR hu (f:=rawMaskFn p v c) (.lam _ _)
  have r:=rawCompileRep p v c mv mc vr cr (fun _=>u) (fun _=>n)
    (fun _=>⟨u,.refl _,hnu⟩)
  obtain ⟨z,hz,hrep⟩:=r
  exact ⟨z,silentTrans e (silentTrans (rawMaskApply p v c hnu.1) hz),hrep⟩

/-- Two beta steps of the literal curried comparator, with the original
supplied input terms preserved through the binders. -/
theorem rawCmpFirst (p : Expr 2) (v c : Term) {t : Term} (ht : Value t) :
    Silent (.app (rawCmpFn p v c) t)
      (.lam CN (rawCompile p (v.ren (·+1)) (c.ren (·+1))
        (Fin.cases (t.ren (·+1)) (fun _=>.var 0)))) := by
  let body : Term := .lam CN (rawCompile p ((v.ren (·+1)).ren (·+1)) ((c.ren (·+1)).ren (·+1))
    (Fin.cases (.var 1) (fun _=>.var 0)))
  have h := silentBeta CN body ht
  have e : body.plug t = .lam CN (rawCompile p (v.ren (·+1)) (c.ren (·+1))
      (Fin.cases (t.ren (·+1)) (fun _=>.var 0))) := by
    unfold body Term.plug
    simp only [Term.sub,rawCompileSub]
    congr 1
    rw [termSubLift,termSubLift]
    change rawCompile p ((v.ren (·+1)).plug t |>.ren (·+1)) ((c.ren (·+1)).plug t |>.ren (·+1)) _ = _
    rw [plugLift,plugLift]
    apply congrArg (rawCompile p (v.ren (·+1)) (c.ren (·+1)))
    funext i
    exact Fin.cases rfl (fun j=>Fin.cases rfl (fun z=>Fin.elim0 z) j) i
  rw [e] at h
  exact h

theorem rawCmpSecond (p : Expr 2) (v c t : Term) {u : Term} (hu : Value u) :
    Silent (.app (.lam CN (rawCompile p (v.ren (·+1)) (c.ren (·+1))
      (Fin.cases (t.ren (·+1)) (fun _=>.var 0)))) u)
      (rawCompile p v c (Fin.cases t (fun _=>u))) := by
  let body:=rawCompile p (v.ren (·+1)) (c.ren (·+1)) (Fin.cases (t.ren (·+1)) (fun _=>.var 0))
  have h:=silentBeta CN body hu
  have e : body.plug u=rawCompile p v c (Fin.cases t (fun _=>u)) := by
    unfold body Term.plug
    rw [rawCompileSub]
    change rawCompile p ((v.ren (·+1)).plug u) ((c.ren (·+1)).plug u) _ = _
    rw [plugLift,plugLift]
    apply congrArg (rawCompile p v c)
    funext i
    refine Fin.cases ?_ (fun j=>?_) i
    · exact plugLift t u
    · exact Fin.cases rfl (fun z=>Fin.elim0 z) j
  rw [e] at h
  exact h

theorem rawCmpFnRep (p : Expr 2) (v c : Term) (mv : Nat→Nat) (mc : Nat→Nat→Nat)
    (vr : MaskRep mv v) (cr : CmpRep mc c) :
    CmpRep (fun a b=>eval p mv mc (Fin.cases a (fun _=>b))) (rawCmpFn p v c) := by
  intro a b t u ht hu
  obtain ⟨x,hx,hrx⟩:=ht
  obtain ⟨y,hy,hry⟩:=hu
  have e:=silentTrans (silentAppR hx (f:=rawCmpFn p v c) (.lam _ _)) (rawCmpFirst p v c hrx.1)
  have f:=silentAppL e u
  have g:=silentAppR hy (f:=.lam CN (rawCompile p (v.ren (·+1)) (c.ren (·+1)) (Fin.cases (x.ren (·+1)) (fun _=>.var 0)))) (.lam _ _)
  have k:=rawCmpSecond p v c x hry.1
  have r:=rawCompileRep p v c mv mc vr cr (Fin.cases x (fun _=>y)) (Fin.cases a (fun _=>b))
    (fun i=>Fin.cases ⟨x,.refl _,hrx⟩ (fun _=>⟨y,.refl _,hry⟩) i)
  obtain ⟨z,hz,hrep⟩:=r
  exact ⟨z,silentTrans f (silentTrans g (silentTrans k hz)),hrep⟩

theorem maskFnRep (p : Expr 1) (v : Tm g Δ Γ VTy) (c : Tm g Δ Γ CTy)
    (mv : Nat→Nat) (mc : Nat→Nat→Nat) (vr : MaskRep mv v.term) (cr : CmpRep mc c.term) :
    MaskRep (fun n=>eval p mv mc (fun _=>n)) (maskFn p v c).term := by
  rw [maskFnTerm];exact rawMaskFnRep p _ _ mv mc vr cr
theorem cmpFnRep (p : Expr 2) (v : Tm g Δ Γ VTy) (c : Tm g Δ Γ CTy)
    (mv : Nat→Nat) (mc : Nat→Nat→Nat) (vr : MaskRep mv v.term) (cr : CmpRep mc c.term) :
    CmpRep (fun a b=>eval p mv mc (Fin.cases a (fun _=>b))) (cmpFn p v c).term := by
  rw [cmpFnTerm];exact rawCmpFnRep p _ _ mv mc vr cr

def collapsedMaskFn (v : Tm g Δ Γ VTy) (c : Tm g Δ Γ CTy) (bottom : Nat) : Tm g Δ Γ VTy :=
  maskFn (General.collapsedValid .cmp .mask bottom) v c
def collapsedCmpFn (v : Tm g Δ Γ VTy) (c : Tm g Δ Γ CTy) (bottom : Nat) : Tm g Δ Γ CTy :=
  cmpFn (General.collapsedCmp .cmp .mask bottom) v c

/-- Exact typed numerical collapse under the actual earlier PR index
    functions. A function representation admits arbitrary computed Church
    numerals, and the output is the literal published PR comparator. -/
theorem collapsedMaskRep (v : Tm g Δ Γ VTy) (c : Tm g Δ Γ CTy)
    (vp : Aperture.Bridge.PR 1) (cp : Aperture.Bridge.PR 2) (bottom : Nat)
    (vr : MaskRep (Aperture.Code.unary vp) v.term)
    (cr : CmpRep (Aperture.Bridge.test cp) c.term) :
    MaskRep (Aperture.Code.unary (ClassicalBuchholz.GeneralNumeric.collapsedValid cp vp bottom))
      (collapsedMaskFn v c bottom).term := by
  intro n t ht
  have h:=maskFnRep (General.collapsedValid .cmp .mask bottom) v c
    (Aperture.Code.unary vp) (Aperture.Bridge.test cp) vr cr n t ht
  have e := evalSpecialize (General.collapsedValid .cmp .mask bottom) vp cp
    (Aperture.Bridge.cons n Fin.elim0)
  rw [General.actualCollapseValid] at e
  have he : (Aperture.Bridge.cons n Fin.elim0)=(fun _ : Fin 1=>n) := by
    funext i; exact Fin.cases rfl (fun q=>Fin.elim0 q) i
  change Aperture.Code.unary _ n=eval _ (Aperture.Code.unary vp) (Aperture.Bridge.test cp) _ at e
  rw [he] at e
  rw [e]
  exact h

theorem collapsedCmpRep (v : Tm g Δ Γ VTy) (c : Tm g Δ Γ CTy)
    (vp : Aperture.Bridge.PR 1) (cp : Aperture.Bridge.PR 2) (bottom : Nat)
    (vr : MaskRep (Aperture.Code.unary vp) v.term)
    (cr : CmpRep (Aperture.Bridge.test cp) c.term) :
    CmpRep (Aperture.Bridge.test (ClassicalBuchholz.GeneralNumeric.collapsedCmp cp vp bottom))
      (collapsedCmpFn v c bottom).term := by
  intro a b t u ht hu
  have h:=cmpFnRep (General.collapsedCmp .cmp .mask bottom) v c
    (Aperture.Code.unary vp) (Aperture.Bridge.test cp) vr cr a b t u ht hu
  have e := evalSpecialize (General.collapsedCmp .cmp .mask bottom) vp cp
    (Aperture.Bridge.cons a (Aperture.Bridge.cons b Fin.elim0))
  rw [General.actualCollapseCmp] at e
  have he : (Aperture.Bridge.cons a (Aperture.Bridge.cons b Fin.elim0))=
      Fin.cases (motive:=fun _ : Fin 2=>Nat) a (fun _=>b) := by
    funext i; exact Fin.cases rfl (fun j=>Fin.cases rfl (fun q=>Fin.elim0 q) j) i
  change Aperture.Bridge.test _ a b=eval _ (Aperture.Code.unary vp) (Aperture.Bridge.test cp) _ at e
  rw [he] at e
  rw [e]
  exact h

#print axioms collapsedMaskRep
#print axioms collapsedCmpRep
#print axioms maskFnRep
#print axioms cmpFnRep
#print axioms collapsedMaskFn
#print axioms collapsedCmpFn
end NativeLongAsk.ParametricPR.Typed

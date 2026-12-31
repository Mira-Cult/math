import OrdinalAnalysisAdaptersOrbitPositionsTyped436.PureCollapseIndex
import OrdinalAnalysisAdaptersBuchholzMathlib436.GeneralIndexEval
set_option autoImplicit false
namespace NativeLongAsk.IterativeCollapseTerms
open OrderPotential OrderFormation OrderGradedTyping
open NativeLongAsk ParametricPR
open NativeQuery.NativeSelectedSemantics NativeLazyReceipt
open NativeLongAsk.ParametricPR.Typed (cn cnTerm VTy CTy MaskRep CmpRep rawCompile rawCompileSub rawCompileRep
  compileTerm cnTerm cmpFnSpecialize numericGRep NumericRep NumericFields)
open Aperture.Bridge Aperture.Code
variable {g : Nat} {Δ : List Kind} {Γ : List Ty}

theorem dynamicMaskEval (vp : PR 1) (cp : PR 2) (n b : Nat) :
    eval dynamicCollapseMask (unary vp) (test cp) (Fin.cases n (fun _=>b)) =
      unary (ClassicalBuchholz.GeneralNumeric.collapsedValid cp vp b) n := by
  change eval dynamicCollapseMask (fun x=>vp.eval (cons x Fin.elim0)) (test cp) (Fin.cases n (fun _=>b)) = _
  rw [←evalSpecialize]
  simp only [dynamicCollapseMask,Ops.specializeChoose,Ops.specializeEq,Ops.specializeOne,
    Ops.specializePred,Ops.specializeFirst,Ops.specializeInc,General.specLegalPR,specialize]
  simp only [runChoose,runEq,runOne,runInc,PR.eval,Fin.cases_zero,runPred,runFirst]
  rw [ClassicalBuchholz.GeneralNumeric.collapsedValidEval,ClassicalBuchholz.GeneralNumeric.rawCountableEval]
  rfl

def rawDynamicMask (v c b : Term) : Term :=
  .lam CN (rawCompile dynamicCollapseMask (v.ren (·+1)) (c.ren (·+1))
    (Fin.cases (.var 0) (fun _=>b.ren (·+1))))

theorem dynamicMaskTerm (x : IndexView g Δ Γ) :
    (dynamicCollapsedMask x).term=rawDynamicMask x.mask.term x.cmp.term x.bottom.term := by
  unfold dynamicCollapsedMask rawDynamicMask
  simp only [Tm.lam,compileTerm,Tm.weak,Tm.rename,Tm.var]
  congr 1

theorem rawDynamicMaskApply (v c b : Term) {t : Term} (ht : Value t) :
    Silent (.app (rawDynamicMask v c b) t)
      (rawCompile dynamicCollapseMask v c (Fin.cases t (fun _=>b))) := by
  let body:=rawCompile dynamicCollapseMask (v.ren (·+1)) (c.ren (·+1))
    (Fin.cases (.var 0) (fun _=>b.ren (·+1)))
  have h:=silentBeta CN body ht
  have e : body.plug t=rawCompile dynamicCollapseMask v c (Fin.cases t (fun _=>b)) := by
    unfold body Term.plug
    rw [rawCompileSub]
    change rawCompile dynamicCollapseMask ((v.ren (·+1)).plug t) ((c.ren (·+1)).plug t) _ = _
    rw [plugLift,plugLift]
    apply congrArg (rawCompile dynamicCollapseMask v c)
    funext i
    refine Fin.cases ?_ (fun j=>?_) i
    · rfl
    · exact Fin.cases (plugLift b t) (fun q=>Fin.elim0 q) j
  rw [e] at h
  exact h

theorem dynamicMaskRep (x : IndexView g Δ Γ) (vp : PR 1) (cp : PR 2) (b : Nat)
    (br : NumRep b x.bottom.term) (vr : MaskRep (unary vp) x.mask.term)
    (cr : CmpRep (test cp) x.cmp.term) :
    MaskRep (unary (ClassicalBuchholz.GeneralNumeric.collapsedValid cp vp b))
      (dynamicCollapsedMask x).term := by
  rw [dynamicMaskTerm]
  intro n t ht
  obtain ⟨u,hu,hnu⟩:=ht
  have h:=rawCompileRep dynamicCollapseMask x.mask.term x.cmp.term (unary vp) (test cp)
    vr cr (Fin.cases u (fun _=>x.bottom.term)) (Fin.cases n (fun _=>b))
    (fun i=>Fin.cases ⟨u,.refl _,hnu⟩ (fun _=>br) i)
  rw [dynamicMaskEval] at h
  obtain ⟨z,hz,hr⟩:=h
  exact ⟨z,silentTrans (silentAppR hu (f:=rawDynamicMask x.mask.term x.cmp.term x.bottom.term) (.lam _ _))
      (silentTrans (rawDynamicMaskApply _ _ _ hnu.1) hz),hr⟩

theorem rawCollapsedCmpRep (x : IndexView g Δ Γ) (vp : PR 1) (cp : PR 2)
    (vr : MaskRep (unary vp) x.mask.term) (cr : CmpRep (test cp) x.cmp.term) :
    CmpRep (test (ClassicalBuchholz.GeneralNumeric.collapsedRawCmp cp))
      (rawCollapsedCmp x).term := by
  have h:=cmpFnSpecialize (General.collapsedRawCmp .cmp) x.mask x.cmp vp cp vr cr
  simpa [rawCollapsedCmp,specialize] using h

/-- Numerical representation of an actual concrete view; the decoration
field has its independent coherent-tree specification. -/
def IndexNumericRep (x : IndexView g Δ Γ) (p : ClassicalBuchholz.GeneralNumeric.IndexPrograms) : Prop :=
  NumRep p.bottom x.bottom.term ∧ MaskRep (unary p.mask) x.mask.term ∧ CmpRep (test p.padded) x.cmp.term

theorem collapseViewNumericRep (x : IndexView g Δ Γ) (p : ClassicalBuchholz.GeneralNumeric.IndexPrograms)
    (h : IndexNumericRep x p) : IndexNumericRep (collapseIndexView x) p.collapse := by
  have mask := dynamicMaskRep x p.mask p.padded p.bottom h.1 h.2.1 h.2.2
  have raw := rawCollapsedCmpRep x p.mask p.padded h.2.1 h.2.2
  have cmp := cmpFnSpecialize (General.pad .cmp .mask)
    (dynamicCollapsedMask x) (rawCollapsedCmp x)
    (ClassicalBuchholz.GeneralNumeric.collapsedValid p.padded p.mask p.bottom)
    (ClassicalBuchholz.GeneralNumeric.collapsedRawCmp p.padded) mask raw
  refine ⟨?_,mask,?_⟩
  · change NumRep 1 (cn (g:=g) (Δ:=Δ) (Γ:=Γ) 1).term
    rw [cnTerm]
    exact canonicalNumRep 1
  · simpa [collapseIndexView,ClassicalBuchholz.GeneralNumeric.IndexPrograms.collapse,
      ClassicalBuchholz.GeneralNumeric.IndexPrograms.padded,specialize] using cmp

#print axioms dynamicMaskEval
#print axioms dynamicMaskRep
#print axioms rawCollapsedCmpRep
#print axioms collapseViewNumericRep
end NativeLongAsk.IterativeCollapseTerms

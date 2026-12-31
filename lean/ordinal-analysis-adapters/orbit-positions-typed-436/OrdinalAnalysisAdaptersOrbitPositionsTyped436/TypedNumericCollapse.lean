import OrdinalAnalysisAdaptersOrbitPositionsTyped436.ParametricFunctionTerms
import OrdinalAnalysisAdaptersBuchholzMathlib436.GeneralIterationDefs
set_option autoImplicit false
namespace NativeLongAsk.ParametricPR.Typed
open OrderPotential OrderFormation OrderGradedTyping IterativeCollapseTerms
open NativeQuery.NativeSelectedSemantics
open NativeLongAsk NativeLazyReceipt Aperture.Bridge Aperture.Code
variable {g : Nat} {Δ : List Kind} {Γ : List Ty}

/-- Exact observable semantics of all specialized parameterized numerical
functions, including the actual published collapse code. -/
theorem maskFnSpecialize (p : Expr 1) (v : Tm g Δ Γ VTy) (c : Tm g Δ Γ CTy)
    (vp : PR 1) (cp : PR 2) (vr : MaskRep (unary vp) v.term) (cr : CmpRep (test cp) c.term) :
    MaskRep (unary (specialize p vp cp)) (maskFn p v c).term := by
  intro n t ht
  have h:=maskFnRep p v c (unary vp) (test cp) vr cr n t ht
  have e := evalSpecialize p vp cp (Aperture.Bridge.cons n Fin.elim0)
  have he : (Aperture.Bridge.cons n Fin.elim0)=(fun _ : Fin 1=>n) := by
    funext i; exact Fin.cases rfl (fun q=>Fin.elim0 q) i
  change unary _ n=eval _ (unary vp) (test cp) _ at e
  rw [he] at e
  rw [e]
  exact h
theorem cmpFnSpecialize (p : Expr 2) (v : Tm g Δ Γ VTy) (c : Tm g Δ Γ CTy)
    (vp : PR 1) (cp : PR 2) (vr : MaskRep (unary vp) v.term) (cr : CmpRep (test cp) c.term) :
    CmpRep (test (specialize p vp cp)) (cmpFn p v c).term := by
  intro a b t u ht hu
  have h:=cmpFnRep p v c (unary vp) (test cp) vr cr a b t u ht hu
  have e := evalSpecialize p vp cp (Aperture.Bridge.cons a (Aperture.Bridge.cons b Fin.elim0))
  have he : (Aperture.Bridge.cons a (Aperture.Bridge.cons b Fin.elim0))=
      Fin.cases (motive:=fun _ : Fin 2=>Nat) a (fun _=>b) := by
    funext i; exact Fin.cases rfl (fun j=>Fin.cases rfl (fun q=>Fin.elim0 q) j) i
  change test _ a b=eval _ (unary vp) (test cp) _ at e
  rw [he] at e
  rw [e]
  exact h

def prependMaskFn (v : Tm g Δ Γ VTy) (c : Tm g Δ Γ CTy) (bottom : Nat) : Tm g Δ Γ VTy :=
  maskFn (General.prependTopValid .mask bottom) v c
def prependCmpFn (v : Tm g Δ Γ VTy) (c : Tm g Δ Γ CTy) (bottom : Nat) : Tm g Δ Γ CTy :=
  cmpFn (General.prependTopCmp .cmp .mask bottom) v c

theorem prependMaskRep (v : Tm g Δ Γ VTy) (c : Tm g Δ Γ CTy)
    (vp : PR 1) (cp : PR 2) (bottom : Nat)
    (vr : MaskRep (unary vp) v.term) (cr : CmpRep (test cp) c.term) :
    MaskRep (unary (ClassicalBuchholz.GeneralNumeric.prependTopValid vp bottom))
      (prependMaskFn v c bottom).term := by
  have h:=maskFnSpecialize (General.prependTopValid .mask bottom) v c vp cp vr cr
  simpa [prependMaskFn,specialize] using h

theorem prependCmpRep (v : Tm g Δ Γ VTy) (c : Tm g Δ Γ CTy)
    (vp : PR 1) (cp : PR 2) (bottom : Nat)
    (vr : MaskRep (unary vp) v.term) (cr : CmpRep (test cp) c.term) :
    CmpRep (test (ClassicalBuchholz.GeneralNumeric.prependTopCmp cp vp bottom))
      (prependCmpFn v c bottom).term := by
  have h:=cmpFnSpecialize (General.prependTopCmp .cmp .mask bottom) v c vp cp vr cr
  simpa [prependCmpFn,specialize] using h

/-- Pure numeric components of a coherent index record. -/
structure NumericFields (g : Nat) (Δ : List Kind) (Γ : List Ty) where
  mask : Tm g Δ Γ VTy
  cmp : Tm g Δ Γ CTy

def NumericFields.prepend (x : NumericFields g Δ Γ) (bottom : Nat) : NumericFields g Δ Γ :=
  ⟨prependMaskFn x.mask x.cmp bottom,prependCmpFn x.mask x.cmp bottom⟩
def NumericFields.collapse (x : NumericFields g Δ Γ) (bottom : Nat) : NumericFields g Δ Γ :=
  ⟨collapsedMaskFn x.mask x.cmp bottom,collapsedCmpFn x.mask x.cmp bottom⟩
def NumericFields.G (x : NumericFields g Δ Γ) (bottom : Nat) : NumericFields g Δ Γ :=
  (x.prepend bottom).collapse (Aperture.Batch.encode 1 0)

def NumericRep (x : NumericFields g Δ Γ) (p : ClassicalBuchholz.GeneralNumeric.IndexPrograms) : Prop :=
  MaskRep (unary p.mask) x.mask.term ∧ CmpRep (test p.padded) x.cmp.term

theorem numericPrependRep (x : NumericFields g Δ Γ) (p : ClassicalBuchholz.GeneralNumeric.IndexPrograms)
    (h : NumericRep x p) : NumericRep (x.prepend p.bottom) p.prepend :=
  ⟨prependMaskRep x.mask x.cmp p.mask p.padded p.bottom h.1 h.2,
    prependCmpRep x.mask x.cmp p.mask p.padded p.bottom h.1 h.2⟩
theorem numericCollapseRep (x : NumericFields g Δ Γ) (p : ClassicalBuchholz.GeneralNumeric.IndexPrograms)
    (h : NumericRep x p) : NumericRep (x.collapse p.bottom) p.collapse :=
  ⟨collapsedMaskRep x.mask x.cmp p.mask p.padded p.bottom h.1 h.2,
    collapsedCmpRep x.mask x.cmp p.mask p.padded p.bottom h.1 h.2⟩

theorem numericGRep (x : NumericFields g Δ Γ) (p : ClassicalBuchholz.GeneralNumeric.IndexPrograms)
    (h : NumericRep x p) : NumericRep (x.G p.bottom) p.G :=
  numericCollapseRep (x.prepend p.bottom) p.prepend (numericPrependRep x p h)

#print axioms maskFnSpecialize
#print axioms cmpFnSpecialize
#print axioms numericGRep
end NativeLongAsk.ParametricPR.Typed

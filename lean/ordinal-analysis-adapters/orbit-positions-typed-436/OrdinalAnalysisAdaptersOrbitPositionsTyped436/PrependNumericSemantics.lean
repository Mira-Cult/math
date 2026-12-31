import OrdinalAnalysisAdaptersOrbitPositionsTyped436.PrependIndexTerms
import OrdinalAnalysisAdaptersOrbitPositionsTyped436.NumericUtilitiesSemantics
import OrdinalAnalysisAdaptersBuchholzMathlib436.GeneralIndexEval
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 2500000
namespace NativeLongAsk.IterativeCollapseTerms
open NativeLongAsk.ParametricPR NativeLongAsk.ParametricPR.Typed
open NativeQuery.NativeSelectedSemantics
open Aperture.Bridge Aperture.Code Aperture.Batch
open ClassicalBuchholz.GeneralNumeric (prependSwap prependTopValid prependTopCmp)
variable {g : Nat} {Δ : List Kind} {Γ : List Ty}

def shiftedLabel (a : Nat) : Nat := unary prependSwap (if a=1 then encode 0 1 else encode 1 a)
def unshiftedLabel (a : Nat) : Nat := let p := decode (unary prependSwap a); if p.1=0 then 1 else p.2

theorem shiftEval (v : PR 1) (c : PR 2) (a : Nat) :
    unary (specialize shiftExpr v c) a = shiftedLabel a := by
  unfold shiftExpr shiftedLabel
  simp only [Ops.specializeOne,General.specPrependSwap,Ops.specializeEq,Ops.specializeConstant,Ops.specializePair,specialize]
  unfold unary
  simp only [runOne,runEq,runConstant,runPair,PR.eval,cons,Fin.cases_zero]
  rfl

theorem unshiftEval (v : PR 1) (c : PR 2) (a : Nat) :
    unary (specialize unshiftExpr v c) a = unshiftedLabel a := by
  unfold unshiftExpr unshiftedLabel
  simp only [Ops.specializeOne,General.specPrependSwap,Ops.specializeChoose,Ops.specializeFirst,Ops.specializeSecond,Ops.specializeConstant,specialize]
  unfold unary
  simp only [runChoose,runOne,runFirst,runSecond,runConstant,PR.eval,cons,Fin.cases_zero]
  rfl

theorem shiftNumeralRep (x : Tm g Δ Γ CN) {a : Nat} (hx : NumRep a x.term) : NumRep (shiftedLabel a) (shiftNumeral x).term := by
  have h := compileRep shiftExpr dummyMask dummyCmp (fun _=>0) (fun _ _=>0) dummyMaskRep dummyCmpRep (fun _=>x) (cons a Fin.elim0)
    (fun i=>Fin.cases hx (fun j=>Fin.elim0 j) i)
  have e := evalSpecialize shiftExpr (.zero : PR 1) (.zero : PR 2) (cons a Fin.elim0)
  change unary _ a = _ at e
  rw [shiftEval] at e
  exact e.symm ▸ h

theorem unshiftNumeralRep (x : Tm g Δ Γ CN) {a : Nat} (hx : NumRep a x.term) : NumRep (unshiftedLabel a) (unshiftNumeral x).term := by
  have h := compileRep unshiftExpr dummyMask dummyCmp (fun _=>0) (fun _ _=>0) dummyMaskRep dummyCmpRep (fun _=>x) (cons a Fin.elim0)
    (fun i=>Fin.cases hx (fun j=>Fin.elim0 j) i)
  have e := evalSpecialize unshiftExpr (.zero : PR 1) (.zero : PR 2) (cons a Fin.elim0)
  change unary _ a = _ at e
  rw [unshiftEval] at e
  exact e.symm ▸ h

theorem prependMaskRep (v : IndexView g Δ Γ) (vp : PR 1) (cp : PR 2)
    (vr : MaskRep (unary vp) v.mask.term) (cr : CmpRep (test cp) v.cmp.term) :
    MaskRep (unary (prependTopValid vp 1)) (prependOneView v).mask.term := by
  intro n t ht
  have h:=maskFnRep (General.prependTopValid .mask 1) v.mask v.cmp (unary vp) (test cp) vr cr n t ht
  have e:=evalSpecialize (General.prependTopValid .mask 1) vp cp (cons n Fin.elim0)
  simp only [General.specPrependTopValid,specialize] at e
  have he : (cons n Fin.elim0)=(fun _ : Fin 1=>n) := by funext i; exact Fin.cases rfl (fun q=>Fin.elim0 q) i
  change unary _ n=eval _ (unary vp) (test cp) _ at e
  rw [he] at e
  rw [e]
  exact h

theorem prependCmpRep (v : IndexView g Δ Γ) (vp : PR 1) (cp : PR 2)
    (vr : MaskRep (unary vp) v.mask.term) (cr : CmpRep (test cp) v.cmp.term) :
    CmpRep (test (prependTopCmp cp vp 1)) (prependOneView v).cmp.term := by
  intro a b t u ht hu
  have h:=cmpFnRep (General.prependTopCmp .cmp .mask 1) v.mask v.cmp (unary vp) (test cp) vr cr a b t u ht hu
  have e:=evalSpecialize (General.prependTopCmp .cmp .mask 1) vp cp (cons a (cons b Fin.elim0))
  simp only [General.specPrependTopCmp,specialize] at e
  have he : (cons a (cons b Fin.elim0))=Fin.cases (motive:=fun _ : Fin 2=>Nat) a (fun _=>b) := by
    funext i; exact Fin.cases rfl (fun j=>Fin.cases rfl (fun q=>Fin.elim0 q) j) i
  change test _ a b=eval _ (unary vp) (test cp) _ at e
  rw [he] at e
  rw [e]
  exact h

#print axioms shiftNumeralRep
#print axioms unshiftNumeralRep
#print axioms prependMaskRep
#print axioms prependCmpRep
end NativeLongAsk.IterativeCollapseTerms

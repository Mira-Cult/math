import OrdinalAnalysisAdaptersOrbitPositionsTyped436.PrependDecorationSemantics
import OrdinalAnalysisAdaptersOrbitPositionsTyped436.RawDomainSyntax
import OrdinalAnalysisAdaptersBuchholzMathlib436.GeneralIndexEval
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option linter.unusedSimpArgs false
set_option backward.isDefEq.respectTransparency false
namespace NativeLongAsk.IterativeCollapseTerms
open NativeLazyReceipt NativeQuery.NativeSelectedSemantics
open OrderPotential OrderFormation OrderGradedTyping IterativeCollapseTypes
open NativeLongAsk.ParametricPR.Typed
open ClassicalBuchholz.GeneralNumeric
open Aperture.Bridge Aperture.Code Aperture.Batch
variable {g : Nat} {Δ : List Kind} {Γ : List Ty}

def rawPrependDecoration (g : Nat) (t : Term) : Term := (prependAnswer g).run t

theorem rawPrependDecorationExact (t : Tm g Δ Γ J) :
    (prependDecoration t).term=rawPrependDecoration g t.term := by
  simp only [prependDecoration,rawPrependDecoration,JAnswer.run,JAnswer.handlers,prependAnswer,
    jFoldTerm,Values.terms,prependLeafTerm,prependSuccTerm,prependLimitTerm,
    Tm.lam,rawJSuccTerm,rawJLeafTerm,rawJLimitTerm,shiftNumeralTerm,unshiftNumeralTerm,cnTerm,
    Tm.app,Tm.var,Tm.weak,Tm.rename,rawPrependCover]

theorem rawPrependDecorationSub (g : Nat) (t : Term) (f : Nat→Term) :
    (rawPrependDecoration g t).sub f=rawPrependDecoration g (t.sub f) := by
  unfold rawPrependDecoration JAnswer.run JAnswer.handlers prependAnswer
  rw [appsSub]
  simp only [Term.sub,List.map_cons,List.map_nil,closedTmSub]

def rawPrependLookup (g : Nat) (mask lookup : Term) : Term :=
  .lam CN (rawChooseLazy J (.app (mask.ren (·+1)) (.var 0))
    (rawJLeaf (NativeLongAsk.numeral prependBottom))
    (rawChooseLazy J (rawEqZero (.var 0) (NativeLongAsk.numeral prependBottom))
      (rawJLeaf (.var 0)) (rawPrependDecoration g (.app (lookup.ren (·+1)) (rawUnshift (.var 0))))))

theorem rawPrependLookupExact (v : IndexView g Δ Γ) :
    (prependOneView v).lookup.term=rawPrependLookup g (prependOneView v).mask.term v.lookup.term := by
  unfold prependOneView rawPrependLookup
  change Term.lam CN _=_
  simp only [chooseNumeralTerm,numericEqualZeroTerm,rawJLeafTerm,rawPrependDecorationExact,
    unshiftNumeralTerm,cnTerm,Tm.app,Tm.weak,Tm.rename,Tm.var]

theorem rawPrependLookupRun (g : Nat) (mask lookup t u : Term) (h : Silent t u) (vu : Value u) :
    Silent (.app (rawPrependLookup g mask lookup) t)
      (rawChooseLazy J (.app mask u) (rawJLeaf (NativeLongAsk.numeral prependBottom))
        (rawChooseLazy J (rawEqZero u (NativeLongAsk.numeral prependBottom))
          (rawJLeaf u) (rawPrependDecoration g (.app lookup (rawUnshift u))))) := by
  refine silentTrans (silentAppR h (.lam _ _)) ?_
  have e:=silentBeta CN (rawChooseLazy J (.app (mask.ren (·+1)) (.var 0))
    (rawJLeaf (NativeLongAsk.numeral prependBottom))
    (rawChooseLazy J (rawEqZero (.var 0) (NativeLongAsk.numeral prependBottom))
      (rawJLeaf (.var 0)) (rawPrependDecoration g (.app (lookup.ren (·+1)) (rawUnshift (.var 0)))))) vu
  unfold Term.plug at e
  simp only [rawChooseSub,rawJLeafSub,rawEqZeroSub,rawPrependDecorationSub,rawUnshiftSub,
    Term.sub,termSubRen,termSubId,canonicalNumeralSub] at e
  exact e

theorem prependAdmittedOld (vp : PR 1) (hb : unary vp 1≠0) (n : Nat)
    (hn : unary (prependTopValid vp 1) n≠0) :
    unary vp (unshiftedLabel n)≠0 := by
  rw [prependTopValidEval,prependValidEval] at hn
  unfold unshiftedLabel
  cases hd:decode (unary prependSwap n) with
  | mk i a=>
    rw [hd] at hn
    change (if i=0 then (if a≤1 then 1 else 0) else if i=1 then
      (if a=1 then 0 else unary vp a) else 0)≠0 at hn
    change unary vp (if i=0 then 1 else a)≠0
    by_cases hi:i=0
    · rw [ite_eq_left hi]
      exact hb
    · rw [ite_eq_right hi] at hn ⊢
      by_cases hij:i=1
      · rw [ite_eq_left hij] at hn
        by_cases ha:a=1
        · rw [ite_eq_left ha] at hn
          exact False.elim (hn rfl)
        · rw [ite_eq_right ha] at hn
          exact hn
      · rw [ite_eq_right hij] at hn
        exact False.elim (hn rfl)

def prependTreeAt (vp : PR 1) (d : Nat→Decorated) (n : Nat) : Decorated :=
  if unary (prependTopValid vp 1) n=0 then .leaf prependBottom
  else if n=prependBottom then .leaf n else prependTree (d (unshiftedLabel n))

theorem prependLookupRep (v : IndexView g Δ Γ) (vp : PR 1) (cp : PR 2) (d : Nat→Decorated)
    (vr : MaskRep (unary vp) v.mask.term) (cr : CmpRep (test cp) v.cmp.term)
    (hb : unary vp 1≠0)
    (lr : ∀ n,unary vp n≠0→∀ t,NumRep n t→JRep g (d n) (.app v.lookup.term t))
    (n : Nat) (t : Term) (hn : NumRep n t) :
    JRep g (prependTreeAt vp d n) (.app (prependOneView v).lookup.term t) := by
  rw [rawPrependLookupExact]
  obtain ⟨u,hu,hv⟩:=hn
  let mask:=(prependOneView v).mask.term
  let lookup:=v.lookup.term
  have nv:NumRep n u:=⟨u,.refl _,hv⟩
  apply JRep.prefix (rawPrependLookupRun g mask lookup t u hu hv.1)
  have hm:=prependMaskRep v vp cp vr cr n u nv
  have e:=rawChooseLazyRun J (.app mask u) (rawJLeaf (NativeLongAsk.numeral prependBottom))
      (rawChooseLazy J (rawEqZero u (NativeLongAsk.numeral prependBottom))
       (rawJLeaf u) (rawPrependDecoration g (.app lookup (rawUnshift u)))) hm
  unfold prependTreeAt
  by_cases hm0:unary (prependTopValid vp 1) n=0
  · rw [ite_eq_left hm0] at e ⊢
    exact JRep.prefix e (JRep.rawLeaf _ (canonicalNumRep prependBottom))
  · rw [ite_eq_right hm0] at e ⊢
    apply JRep.prefix e
    have he:=rawChooseLazyRun J (rawEqZero u (NativeLongAsk.numeral prependBottom))
      (rawJLeaf u) (rawPrependDecoration g (.app lookup (rawUnshift u)))
      (rawEqZeroRep u (NativeLongAsk.numeral prependBottom) nv (canonicalNumRep prependBottom))
    by_cases en:n=prependBottom
    · simp [en] at he
      rw [ite_eq_left en]
      exact JRep.prefix he (JRep.rawLeaf u nv)
    · simp [en] at he
      rw [ite_eq_right en]
      have hvalid:=prependAdmittedOld vp hb n hm0
      exact JRep.prefix he ((lr (unshiftedLabel n) hvalid (rawUnshift u) (rawUnshiftRep nv)).fold (prependAnswer g))

#print axioms prependLookupRep
end NativeLongAsk.IterativeCollapseTerms

import OrdinalAnalysisAdaptersOrbitPositionsTyped436.RawDecoratedTerms
import OrdinalAnalysisAdaptersOrbitPositionsTyped436.PrependNumericSemantics
import OrdinalAnalysisAdaptersOrbitPositionsTyped436.SelectedNumeralTransport
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 2500000
namespace NativeLongAsk.IterativeCollapseTerms
open IterativeCollapseTypes OrderPotential OrderFormation OrderGradedTyping NativeLazyReceipt
open NativeQuery.NativeSelectedSemantics
open NativeLongAsk.ParametricPR NativeLongAsk.ParametricPR.Typed
open Aperture.Bridge Aperture.Code

def rawShift (x : Term) : Term := rawCompile shiftExpr (.lam CN (numeral 0)) (.lam CN (.lam CN (numeral 0))) (fun _=>x)
def rawUnshift (x : Term) : Term := rawCompile unshiftExpr (.lam CN (numeral 0)) (.lam CN (.lam CN (numeral 0))) (fun _=>x)

theorem rawShiftRep {x : Term} {a : Nat} (hx : NumRep a x) : NumRep (shiftedLabel a) (rawShift x) := by
  have h := rawCompileRep shiftExpr _ _ (fun _=>0) (fun _ _=>0) zeroMaskRawRep zeroCmpRawRep
    (fun _=>x) (cons a Fin.elim0) (fun i=>Fin.cases hx (fun j=>Fin.elim0 j) i)
  have e := evalSpecialize shiftExpr (.zero : PR 1) (.zero : PR 2) (cons a Fin.elim0)
  change unary _ a=_ at e
  rw [shiftEval] at e
  exact e.symm ▸ h

theorem rawUnshiftRep {x : Term} {a : Nat} (hx : NumRep a x) : NumRep (unshiftedLabel a) (rawUnshift x) := by
  have h := rawCompileRep unshiftExpr _ _ (fun _=>0) (fun _ _=>0) zeroMaskRawRep zeroCmpRawRep
    (fun _=>x) (cons a Fin.elim0) (fun i=>Fin.cases hx (fun j=>Fin.elim0 j) i)
  have e := evalSpecialize unshiftExpr (.zero : PR 1) (.zero : PR 2) (cons a Fin.elim0)
  change unary _ a=_ at e
  rw [unshiftEval] at e
  exact e.symm ▸ h

theorem rawShiftSub (x : Term) (f : Nat→Term) : (rawShift x).sub f = rawShift (x.sub f) := by
  simp [rawShift,rawCompileSub,Term.sub,canonicalNumeralSub]
theorem rawUnshiftSub (x : Term) (f : Nat→Term) : (rawUnshift x).sub f = rawUnshift (x.sub f) := by
  simp [rawUnshift,rawCompileSub,Term.sub,canonicalNumeralSub]

theorem shiftNumeralTerm {g : Nat} {Δ : List Kind} {Γ : List Ty} (x : Tm g Δ Γ CN) :
    (shiftNumeral x).term=rawShift x.term := by
  unfold shiftNumeral rawShift
  have e := compileTerm shiftExpr (Tm.lam (cnGraded _ _) (cn 0)) (Tm.lam (cnGraded _ _) (Tm.lam (cnGraded _ _) (cn 0))) (fun _=>x)
  simpa only [Tm.lam,cnTerm] using e
theorem unshiftNumeralTerm {g : Nat} {Δ : List Kind} {Γ : List Ty} (x : Tm g Δ Γ CN) :
    (unshiftNumeral x).term=rawUnshift x.term := by
  unfold unshiftNumeral rawUnshift
  have e := compileTerm unshiftExpr (Tm.lam (cnGraded _ _) (cn 0)) (Tm.lam (cnGraded _ _) (Tm.lam (cnGraded _ _) (cn 0))) (fun _=>x)
  simpa only [Tm.lam,cnTerm] using e

def prependTree : Decorated → Decorated
  | .leaf a => .succ (shiftedLabel a) (.leaf prependBottom)
  | .succ a d => .succ (shiftedLabel a) (prependTree d)
  | .limit a c ds => .limit (shiftedLabel a) (fun n=>c (unshiftedLabel n)) (fun n=>prependTree (ds n))

theorem JRep.after {g : Nat} {d : Decorated} {t u : Term} (h : Silent t u) (r : JRep g d t) : JRep g d u := by
  obtain ⟨v,e,hv,p⟩:=r
  exact ⟨v,silentCancel h e hv,hv,p⟩

theorem jFamilyValue {g : Nat} {ds : Nat→Decorated} {t : Term}
    (r : ∀ n x,NumRep n x→JRep g (ds n) (.app t x)) :
    ∃ v,Silent t v ∧ Value v ∧ ∀ n x,NumRep n x→JRep g (ds n) (.app v x) := by
  obtain ⟨v,h,hv,_⟩ := r 0 (numeral 0) (canonicalNumRep 0)
  obtain ⟨a,b,x,ht,hx,hvx,hr⟩:=silentAppToValue h hv _ _ rfl
  exact ⟨_,ht,.lam _ _,fun n x hx => (r n x hx).after (silentAppL ht x)⟩

/-- Raw transformed limit cover, with exact old-label decoding. -/
def rawPrependCover (c : Term) : Term := .lam CN (.app (c.ren (·+1)) (rawUnshift (.var 0)))
theorem rawPrependCoverSub (c : Term) (f : Nat→Term) :
    (rawPrependCover c).sub f=rawPrependCover (c.sub f) := by
  simp [rawPrependCover,Term.sub,rawUnshiftSub,termSubLift,Term.upSub]
theorem rawPrependCoverRep (c : Term) (cover : Nat→Nat) (r : MaskRep cover c) :
    MaskRep (fun n=>cover (unshiftedLabel n)) (rawPrependCover c) := by
  intro n x hx
  obtain ⟨v,e,hv⟩:=hx
  have he := silentBeta CN (.app (c.ren (·+1)) (rawUnshift (.var 0))) hv.1
  have eq : (Term.app (c.ren (·+1)) (rawUnshift (.var 0))).plug v = .app c (rawUnshift v) := by
    unfold Term.plug
    simp [Term.sub,termSubRen,termSubId,rawUnshiftSub]
  rw [eq] at he
  exact numRepPrefix (silentTrans (silentAppR e (.lam _ _)) he) (r _ _ (rawUnshiftRep ⟨v,.refl _,hv⟩))

#print axioms rawShiftRep
#print axioms rawUnshiftRep
#print axioms jFamilyValue
#print axioms rawPrependCoverRep
end NativeLongAsk.IterativeCollapseTerms

import OrdinalAnalysisAdaptersOrbitPositionsTyped436.RawLiftSyntax
import OrdinalAnalysisAdaptersOrbitPositionsTyped436.RawPackCoordinateRun
import OrdinalAnalysisAdaptersOrbitPositionsTyped436.GeneratedRootExtractRep
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false
namespace NativeLongAsk.IterativeCollapseTerms
open IterativeCollapseTypes OrderFormation OrderGradedTyping NativeLazyReceipt NativeQuery.NativeSelectedSemantics
open Abstract

def rawChildExtractBody (P A : Ty) (m b p : Term) : Term := .app (rawLiftFnAt P A m)
  (rawExtractAt P A m b (rawWApplyAt P A (.app (rawBank p) b) m))
def rawChildExtract (u b p : Term) : Term := .app (.spec u L)
    (.gen .star (.gen .star (.lam (M (.var 1) (.var 0))
      (rawChildExtractBody (.var 1) (.var 0) (.var 0) (lexShift b) (lexShift p)))))

variable {g : Nat} {Δ : List Kind} {Γ : List Ty}
theorem rawChildExtractTerm (u : Tm g Δ Γ U) (b : Tm g Δ Γ CN) (p : Tm g Δ Γ PL) :
    (childExtract u b p).term=rawChildExtract u.term b.term p.term := by
  unfold childExtract rawChildExtract rawChildExtractBody underHidden
  simp only [uUnpack,receiverAbs,Tm.app,Tm.spec,Tm.gen,Tm.lam,castTerm,rawLiftPackageTerm,wApply,
    Tm.weakType,Tm.weak,Tm.rename,Tm.var,lexShift]
  rfl

theorem rawBankSub (p : Term) (σ : Nat→Term) : (rawBank p).sub σ=rawBank (p.sub σ) :=
  rawProjectSub _ _ _ _ _ (by decide)
theorem rawBankTySub (p : Term) (σ : Nat→Ty) : (rawBank p).tySub σ=rawBank (p.tySub σ) := by
  unfold rawBank
  rw [rawProjectTySub]
  simp only [List.map_cons,List.map_nil,Ty.sub,closedCNSub,closedWSub,closedLSub]

theorem rawChildExtractBodySub (P A : Ty) (m b p : Term) (σ : Nat→Term) :
    (rawChildExtractBody P A m b p).sub σ=rawChildExtractBody P A (m.sub σ) (b.sub σ) (p.sub σ) := by
  simp only [rawChildExtractBody,Term.sub,rawLiftFnAtSub,rawExtractSub,rawWApplySub,rawBankSub]

theorem rawChildExtractSub (u b p : Term) (σ : Nat→Term) :
    (rawChildExtract u b p).sub σ=rawChildExtract (u.sub σ) (b.sub σ) (p.sub σ) := by
  simp only [rawChildExtract,Term.sub,rawChildExtractBodySub,lexShiftSubRaw,Term.upSub]

theorem rawChildExtractBodyTySub (P A : Ty) (m b p : Term) (σ : Nat→Ty) :
    (rawChildExtractBody P A m b p).tySub σ=rawChildExtractBody (P.sub σ) (A.sub σ) (m.tySub σ) (b.tySub σ) (p.tySub σ) := by
  simp only [rawChildExtractBody,Term.tySub,rawLiftFnAtTySub,rawExtractTySub,rawWApplyTySub,rawBankTySub]

theorem rawChildExtractRead (m b p : Term) (hm : Value m) :
    Silent (rawChildExtract (rawUPack m) b p) (rawChildExtractBody PL L m b p) := by
  let body:=rawChildExtractBody (.var 1) (.var 0) (.var 0) (lexShift b) (lexShift p)
  refine silentTrans (rawUReceiveSilent m body L hm) ?_
  have e:=termTyPlugTwice body PL L
  apply (congrArg (fun t : Term=>Silent (t.plug m) (rawChildExtractBody PL L m b p)) e).mpr
  dsimp only [body]
  change Silent (((rawChildExtractBody (.var 1) (.var 0) (.var 0) (lexShift b) (lexShift p)).tySub (lexTypes PL L)).plug m) _
  rw [rawChildExtractBodyTySub]
  simp only [lexShiftTySub,Term.tySub,Ty.sub,lexTypes]
  unfold Term.plug
  simp only [rawChildExtractBodySub,termSubRen,termSubId]
  exact .refl _

theorem rawChildExtractPrefix {u v b p : Term} (h : Silent u v) : Silent (rawChildExtract u b p) (rawChildExtract v b p) :=
  silentAppL (silentSpec h L) _

theorem rawExtractShapeExact (valid : Tm g Δ Γ ValidTy) (before : Tm g Δ Γ BeforeTy)
    (tag : Tm g Δ Γ CN) (root : Tm g Δ Γ J) (seed : Tm g Δ Γ L) (child : Tm g Δ Γ ChildTy) :
    (nodeFields valid before tag root seed child).extract.term = .lam CN (.lam PL
      (rawExtractBody valid.term before.term tag.term (rawChildExtract (.app (child.term.ren (·+2)) (.var 1)) (.var 1) (.var 0)))) := by
  let y : Tm g Δ (PL::CN::Γ) CN := (Tm.var 0 rfl (cnGraded _ _) : Tm g Δ (CN::Γ) CN).weak PL
  let p : Tm g Δ (PL::CN::Γ) PL := Tm.var 0 rfl (PLG _ _)
  change Term.lam CN (Term.lam PL (rawChooseLazy L
    (.app (((rawContainsFn valid.term before.term tag.term).ren (·+1)).ren (·+1)) (.var 1)) rawLZero
    (rawChooseLazy L (rawEqZero (.var 1) ((tag.term.ren (·+1)).ren (·+1))) (rawTop (.var 0))
      (childExtract ((weakenPrefix child [PL,CN]).app y) y p).term))) = _
  rw [rawChildExtractTerm]
  simp only [Tm.app,weakenPrefix,Tm.weak,Tm.rename,Tm.var,termRen_comp]
  rfl

#print axioms rawChildExtractRead
#print axioms rawExtractShapeExact
end NativeLongAsk.IterativeCollapseTerms

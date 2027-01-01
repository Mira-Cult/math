import OrdinalAnalysisAdaptersOrbitPositionsTyped436.RawPackCoordinateRun
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false
namespace NativeLongAsk.IterativeCollapseTerms
open IterativeCollapseTypes OrderFormation OrderGradedTyping NativeLazyReceipt
open NativeQuery.NativeSelectedSemantics

def rawCopyCallback (P A : Ty) (m b f : Term) : Term := .lam P
  (.app (f.ren (·+1)) (rawPackCoordinateAt P A (m.ren (·+1)) (.var 0) (b.ren (·+1))))
def rawCopyHigh (P A : Ty) (m : Term) : Term := .lam CN (.lam (.arr W A)
  (.app (.app (rawPackageField P A (arrows [CN,.arr P A] A) 3 (m.ren (·+2))) (.var 1))
    (rawCopyCallback P A (m.ren (·+2)) (.var 1) (.var 0))))
def rawCopyResult (P A : Ty) (m x : Term) : Term := apps (.spec x A)
    [rawPackageField P A A 8 m,rawPackageField P A (.arr A A) 7 m,rawPackageField P A (.arr (.arr CN A) A) 6 m,rawCopyHigh P A m]
def rawCopyBody (P A : Ty) (m x b : Term) : Term := rawChooseLazy P (.app (rawPackageField P A (.arr CN CN) 10 m) b)
  (.app (rawPackageField P A (.arr A P) 2 m) (rawPackageField P A A 8 m))
  (.app (rawPackageField P A (.arr A P) 2 m) (rawCopyResult P A m x))
def rawCopyCoordinate (x b : Term) : Term := rawWAbstract (rawCopyBody (.var 1) (.var 0) (.var 0) (lexShift x) (lexShift b))

variable {g : Nat} {Δ : List Kind} {Γ : List Ty}
theorem rawCopyCoordinateTerm (x : Tm g Δ Γ L) (b : Tm g Δ Γ CN) : (copyCoordinate x b).term=rawCopyCoordinate x.term b.term := by
  unfold copyCoordinate rawCopyCoordinate rawWAbstract rawCopyBody rawCopyResult rawCopyHigh rawCopyCallback
  simp only [wAbstract,Tm.gen,Tm.lam,Tm.app,Tm.spec,castTerm,chooseNumeral,chooseLazyTerm,rawPackCoordinateTerm,lFold,Values.applyTerm,Values.terms,Tm.var,Tm.weak,Tm.weakType,Tm.rename,weakenPrefix,termRen_comp,lexShift]
  rfl

theorem rawCopyCallbackSub (P A : Ty) (m b f : Term) (s : Nat→Term) :
    (rawCopyCallback P A m b f).sub s=rawCopyCallback P A (m.sub s) (b.sub s) (f.sub s) := by
  simp only [rawCopyCallback,Term.sub,rawPackCoordinateSub,termSubLift,Term.upSub]

theorem rawCopyHighSub (P A : Ty) (m : Term) (s : Nat→Term) : (rawCopyHigh P A m).sub s=rawCopyHigh P A (m.sub s) := by
  unfold rawCopyHigh
  change (lams [CN,.arr W A] _).sub s = _
  rw [lamsSub]
  simp only [Term.sub,rawPackageFieldSub P A _ 3 _ _ (by decide),rawCopyCallbackSub,List.length_cons,List.length_nil,shiftedSub]
  rfl

theorem rawCopyResultSub (P A : Ty) (m x : Term) (s : Nat→Term) :
    (rawCopyResult P A m x).sub s=rawCopyResult P A (m.sub s) (x.sub s) := by
  simp only [rawCopyResult,appsSub,Term.sub,List.map_cons,List.map_nil,rawPackageFieldSub P A _ 8 _ _ (by decide),rawPackageFieldSub P A _ 7 _ _ (by decide),rawPackageFieldSub P A _ 6 _ _ (by decide),rawCopyHighSub]

theorem rawCopyBodySub (P A : Ty) (m x b : Term) (s : Nat→Term) :
    (rawCopyBody P A m x b).sub s=rawCopyBody P A (m.sub s) (x.sub s) (b.sub s) := by
  simp only [rawCopyBody,rawChooseSub,Term.sub,rawPackageFieldSub P A _ 10 _ _ (by decide),rawPackageFieldSub P A _ 2 _ _ (by decide),rawPackageFieldSub P A _ 8 _ _ (by decide),rawCopyResultSub]

theorem rawCopyCoordinateSub (x b : Term) (s : Nat→Term) :
    (rawCopyCoordinate x b).sub s=rawCopyCoordinate (x.sub s) (b.sub s) := by
  simp only [rawCopyCoordinate,rawWAbstract,Term.sub,rawCopyBodySub,lexShiftSubRaw]
  rfl

theorem rawCopyCallbackTySub (P A : Ty) (m b f : Term) (s : Nat→Ty) :
    (rawCopyCallback P A m b f).tySub s=rawCopyCallback (P.sub s) (A.sub s) (m.tySub s) (b.tySub s) (f.tySub s) := by
  simp only [rawCopyCallback,Term.tySub,rawPackCoordinateTySub,termTySubTermRen]

theorem rawCopyHighTySub (P A : Ty) (m : Term) (s : Nat→Ty) :
    (rawCopyHigh P A m).tySub s=rawCopyHigh (P.sub s) (A.sub s) (m.tySub s) := by
  simp only [rawCopyHigh,Term.tySub,Ty.sub,closedCNSub,closedWSub,rawPackageFieldTySub,rawCopyCallbackTySub,termTySubTermRen,arrowsSub,Ty.sub,closedCNSub,List.map_cons,List.map_nil]

theorem rawCopyResultTySub (P A : Ty) (m x : Term) (s : Nat→Ty) :
    (rawCopyResult P A m x).tySub s=rawCopyResult (P.sub s) (A.sub s) (m.tySub s) (x.tySub s) := by
  simp only [rawCopyResult,appsTySub,Term.tySub,List.map_cons,List.map_nil,rawPackageFieldTySub,rawCopyHighTySub,Ty.sub,closedCNSub]

theorem rawCopyBodyTySub (P A : Ty) (m x b : Term) (s : Nat→Ty) :
    (rawCopyBody P A m x b).tySub s=rawCopyBody (P.sub s) (A.sub s) (m.tySub s) (x.tySub s) (b.tySub s) := by
  simp only [rawCopyBody,rawChooseTySub,Term.tySub,rawPackageFieldTySub,rawCopyResultTySub,Ty.sub,closedCNSub]

theorem rawCopyApply (m x b : Term) (hm : Value m) :
    Silent (Abstract.rawWApply (rawCopyCoordinate x b) m) (rawCopyBody PL L m x b) := by
  let body:=rawCopyBody (.var 1) (.var 0) (.var 0) (lexShift x) (lexShift b)
  refine silentTrans (lexicalSilent body PL L m hm) ?_
  have e:=termTyPlugTwice body PL L
  apply (congrArg (fun t : Term=>Silent (t.plug m) (rawCopyBody PL L m x b)) e).mpr
  dsimp only [body]
  change Silent (((rawCopyBody (.var 1) (.var 0) (.var 0) (lexShift x) (lexShift b)).tySub (lexTypes PL L)).plug m) _
  rw [rawCopyBodyTySub]
  simp only [lexShiftTySub,Term.tySub,Ty.sub,lexTypes]
  unfold Term.plug
  simp only [rawCopyBodySub,termSubRen,termSubId]
  exact .refl _

#print axioms rawCopyCoordinateTerm
#print axioms rawCopyApply
end NativeLongAsk.IterativeCollapseTerms

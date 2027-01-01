import OrdinalAnalysisAdaptersOrbitPositionsTyped436.RawLiftSyntax
import OrdinalAnalysisAdaptersOrbitPositionsTyped436.GeneratedPackageIndexAnswerBase
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false
namespace NativeLongAsk.IterativeCollapseTerms
open IterativeCollapseTypes OrderFormation OrderGradedTyping NativeLazyReceipt NativeQuery.NativeSelectedSemantics
open Abstract

def rawChildSeedBody (P A : Ty) (m b : Term) : Term := .app (rawLiftFnAt P A m)
    (.app (rawPackageField P A (.arr CN A) 0 m) b)
def rawChildSeed (u b : Term) : Term := .app (.spec u L)
    (.gen .star (.gen .star (.lam (M (.var 1) (.var 0)) (rawChildSeedBody (.var 1) (.var 0) (.var 0) (lexShift b)))))
def rawChildHighBody (P A : Ty) (m b w : Term) : Term := .app (rawLiftFnAt P A m)
    (rawExtractAt P A m b (rawWApplyAt P A w m))
def rawChildHighApply (u b w : Term) : Term := .app (.spec u L)
    (.gen .star (.gen .star (.lam (M (.var 1) (.var 0)) (rawChildHighBody (.var 1) (.var 0) (.var 0) (lexShift b) (lexShift w)))))
def rawSeedHighCallback (u : Term) : Term := .lam W (rawChildHighApply (u.ren (·+1)) (rawChildTag (u.ren (·+1))) (.var 0))
def rawChildHighIdentity (u : Term) : Term := rawLHigh (rawChildTag u) (rawSeedHighCallback u)
def rawSeedChildren (f : Term) : Term := .lam CN (rawChildSeed (.app (f.ren (·+1)) (.var 0)) (rawChildTag (.app (f.ren (·+1)) (.var 0))))

variable {g : Nat} {Δ : List Kind} {Γ : List Ty}
theorem rawChildSeedTerm (u : Tm g Δ Γ U) (b : Tm g Δ Γ CN) : (childSeed u b).term=rawChildSeed u.term b.term := by
  unfold childSeed rawChildSeed rawChildSeedBody underHidden
  simp only [uUnpack,receiverAbs,Tm.app,Tm.spec,Tm.gen,Tm.lam,castTerm,rawLiftPackageTerm,Tm.weakType,Tm.weak,Tm.rename,Tm.var,lexShift]
  rfl

theorem rawChildHighIdentityTerm (u : Tm g Δ Γ U) : (childHighIdentity u).term=rawChildHighIdentity u.term := by
  unfold childHighIdentity rawChildHighIdentity rawSeedHighCallback rawChildHighApply rawChildHighBody
  simp only [rawLHighTerm,Tm.lam,Tm.app,Tm.weak,Tm.rename,Tm.var,rawChildTagTermOpen,rawLiftPackageTerm,uUnpack,receiverAbs,
    Tm.gen,Tm.spec,castTerm,wApply,underHidden,Tm.weakType,lexShift]
  rfl

theorem lexShiftSubSeed (t : Term) (σ : Nat→Term) :
    (lexShift t).sub (Term.upSub (fun i=>((σ i).tyRen (·+1)).tyRen (·+1)))=lexShift (t.sub σ) := by
  unfold lexShift
  rw [termSubLift,termTyRenSub,termTyRenSub]

theorem rawChildSeedBodySub (P A : Ty) (m b : Term) (σ : Nat→Term) :
    (rawChildSeedBody P A m b).sub σ=rawChildSeedBody P A (m.sub σ) (b.sub σ) := by
  simp only [rawChildSeedBody,Term.sub,rawLiftFnAtSub,rawPackageFieldSub P A _ 0 _ _ (by decide)]
theorem rawChildSeedSub (u b : Term) (σ : Nat→Term) :
    (rawChildSeed u b).sub σ=rawChildSeed (u.sub σ) (b.sub σ) := by
  simp only [rawChildSeed,Term.sub,rawChildSeedBodySub,lexShiftSubSeed,Term.upSub]

theorem rawChildHighBodySub (P A : Ty) (m b w : Term) (σ : Nat→Term) :
    (rawChildHighBody P A m b w).sub σ=rawChildHighBody P A (m.sub σ) (b.sub σ) (w.sub σ) := by
  simp only [rawChildHighBody,Term.sub,rawLiftFnAtSub,rawExtractSub,rawWApplySub]
theorem rawChildHighApplySub (u b w : Term) (σ : Nat→Term) :
    (rawChildHighApply u b w).sub σ=rawChildHighApply (u.sub σ) (b.sub σ) (w.sub σ) := by
  simp only [rawChildHighApply,Term.sub,rawChildHighBodySub,lexShiftSubSeed,Term.upSub]
theorem rawSeedHighCallbackSub (u : Term) (σ : Nat→Term) :
    (rawSeedHighCallback u).sub σ=rawSeedHighCallback (u.sub σ) := by
  simp only [rawSeedHighCallback,Term.sub,rawChildHighApplySub,rawChildTagSub,termSubLift,Term.upSub]
theorem rawChildHighIdentitySub (u : Term) (σ : Nat→Term) :
    (rawChildHighIdentity u).sub σ=rawChildHighIdentity (u.sub σ) := by
  simp only [rawChildHighIdentity,rawLHighSub,rawChildTagSub,rawSeedHighCallbackSub]
theorem rawSeedChildrenSub (f : Term) (σ : Nat→Term) : (rawSeedChildren f).sub σ=rawSeedChildren (f.sub σ) := by
  simp only [rawSeedChildren,Term.sub,rawChildSeedSub,rawChildTagSub,termSubLift,Term.upSub]

theorem rawChildSeedBodyTySub (P A : Ty) (m b : Term) (σ : Nat→Ty) :
    (rawChildSeedBody P A m b).tySub σ=rawChildSeedBody (P.sub σ) (A.sub σ) (m.tySub σ) (b.tySub σ) := by
  simp only [rawChildSeedBody,Term.tySub,rawLiftFnAtTySub,rawPackageFieldTySub,Ty.sub,closedCNSub]
theorem rawChildHighBodyTySub (P A : Ty) (m b w : Term) (σ : Nat→Ty) :
    (rawChildHighBody P A m b w).tySub σ=rawChildHighBody (P.sub σ) (A.sub σ) (m.tySub σ) (b.tySub σ) (w.tySub σ) := by
  simp only [rawChildHighBody,Term.tySub,rawLiftFnAtTySub,rawExtractTySub,rawWApplyTySub]

theorem rawChildSeedRead (m b : Term) (hm : Value m) : Silent (rawChildSeed (rawUPack m) b) (rawChildSeedBody PL L m b) := by
  let body:=rawChildSeedBody (.var 1) (.var 0) (.var 0) (lexShift b)
  refine silentTrans (rawUReceiveSilent m body L hm) ?_
  have e:=termTyPlugTwice body PL L
  apply (congrArg (fun t : Term=>Silent (t.plug m) (rawChildSeedBody PL L m b)) e).mpr
  dsimp only [body]
  change Silent (((rawChildSeedBody (.var 1) (.var 0) (.var 0) (lexShift b)).tySub (lexTypes PL L)).plug m) _
  rw [rawChildSeedBodyTySub]
  simp only [lexShiftTySub,Term.tySub,Ty.sub,lexTypes]
  unfold Term.plug
  simp only [rawChildSeedBodySub,termSubRen,termSubId]
  exact .refl _

theorem rawChildHighRead (m b w : Term) (hm : Value m) : Silent (rawChildHighApply (rawUPack m) b w) (rawChildHighBody PL L m b w) := by
  let body:=rawChildHighBody (.var 1) (.var 0) (.var 0) (lexShift b) (lexShift w)
  refine silentTrans (rawUReceiveSilent m body L hm) ?_
  have e:=termTyPlugTwice body PL L
  apply (congrArg (fun t : Term=>Silent (t.plug m) (rawChildHighBody PL L m b w)) e).mpr
  dsimp only [body]
  change Silent (((rawChildHighBody (.var 1) (.var 0) (.var 0) (lexShift b) (lexShift w)).tySub (lexTypes PL L)).plug m) _
  rw [rawChildHighBodyTySub]
  simp only [lexShiftTySub,Term.tySub,Ty.sub,lexTypes]
  unfold Term.plug
  simp only [rawChildHighBodySub,termSubRen,termSubId]
  exact .refl _

#print axioms rawChildSeedRead
#print axioms rawChildHighRead
end NativeLongAsk.IterativeCollapseTerms

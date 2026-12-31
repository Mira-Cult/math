import OrdinalAnalysisAdaptersOrbitPositionsTyped436.GeneratedPackageContainsAnswer
import OrdinalAnalysisAdaptersOrbitPositionsTyped436.IterativeTypeSubstitution
import OrdinalAnalysisAdaptersOrbitPositionsTyped436.RawDecoratedTerms
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 3000000
namespace NativeLongAsk.IterativeCollapseTerms
open IterativeCollapseTypes OrderPotential OrderFormation OrderGradedTyping NativeLazyReceipt
open NativeQuery.NativeSelectedSemantics
open NativeLongAsk.ParametricPR.Typed (MaskRep CmpRep)
variable {g : Nat} {Δ : List Kind} {Γ : List Ty}

def rawChildIndex (u b : Term) : Term := .app (.spec u J)
    (.gen .star (.gen .star (.lam (M (.var 1) (.var 0))
      (.app (rawProject (MFields (.var 1) (.var 0)) (.arr CN J) 9 (.var 0))
        ((b.tyRen (·+2)).ren (·+1))))))

theorem rawChildIndexTerm (u : Tm g Δ Γ U) (b : Tm g Δ Γ CN) : (childIndex u b).term=rawChildIndex u.term b.term := by
  unfold childIndex rawChildIndex underHidden
  simp only [uUnpack,Tm.app,Tm.spec,castTerm,receiverAbs,Tm.gen,Tm.lam,Tm.weak,Tm.rename,Tm.weakType]
  rw [termTyRen_comp]
  rfl

theorem rawChildIndexSub (u b : Term) (σ : Nat→Term) : (rawChildIndex u b).sub σ=rawChildIndex (u.sub σ) (b.sub σ) := by
  unfold rawChildIndex
  simp only [Term.sub,rawProjectSub,Term.upSub,termSubRen,termTyRen_comp,termRen_tyRen]
  rw [termTyRenSub,termRenSub]
  rfl

theorem rawChildIndexRead (m b : Term) (hm : Value m) :
    Silent (rawChildIndex (rawUPack m) b) (.app (rawProject (MFields PL L) (.arr CN J) 9 m) b) := by
  unfold rawChildIndex
  have h:=rawUReceiveSilent m (.app (rawProject (MFields (.var 1) (.var 0)) (.arr CN J) 9 (.var 0)) ((b.tyRen (·+2)).ren (·+1))) J hm
  have eq : hiddenBody (.app (rawProject (MFields (.var 1) (.var 0)) (.arr CN J) 9 (.var 0))
        ((b.tyRen (·+2)).ren (·+1))) PL L m =
      .app (rawProject (MFields PL L) (.arr CN J) 9 m) b := by
    unfold hiddenBody typePop
    have h₁:=termTyPlugTwice ((rawProject (MFields (.var 1) (.var 0)) (.arr CN J) 9 (.var 0)).app ((b.tyRen (·+2)).ren (·+1))) PL L
    refine (congrArg (fun x=>x.plug m) h₁).trans ?_
    simp only [Term.tySub,Term.plug,Term.sub,termTySubTermRen,termTySubRen,termSubRen,termSubId,termTySubId]
    rfl
  rw [eq] at h
  exact h

def rawIndexAt (v c a root child b : Term) : Term :=
  rawChooseLazy J (.app (rawContainsFn v c a) b) (rawJLeaf (numeral 0))
    (rawChooseLazy J (rawEqZero b a) root (rawChildIndex (.app child b) b))
def rawIndexFn (v c a root child : Term) : Term := .lam CN
  (rawIndexAt (v.ren (·+1)) (c.ren (·+1)) (a.ren (·+1)) (root.ren (·+1)) (child.ren (·+1)) (.var 0))

theorem rawIndexAtSub (v c a root child b : Term) (σ : Nat→Term) :
    (rawIndexAt v c a root child b).sub σ=rawIndexAt (v.sub σ) (c.sub σ) (a.sub σ) (root.sub σ) (child.sub σ) (b.sub σ) := by
  unfold rawIndexAt
  simp only [rawChooseSub,rawContainsFnSub,rawJLeafSub,canonicalNumeralSub,rawEqZeroSub,rawChildIndexSub,Term.sub]

theorem rawIndexFnSub (v c a root child : Term) (σ : Nat→Term) :
    (rawIndexFn v c a root child).sub σ=rawIndexFn (v.sub σ) (c.sub σ) (a.sub σ) (root.sub σ) (child.sub σ) := by
  unfold rawIndexFn
  simp only [Term.sub,rawIndexAtSub,termSubLift,Term.upSub]

theorem rawIndexFnApply (v c a root child b : Term) (hb : Value b) :
    Silent (.app (rawIndexFn v c a root child) b) (rawIndexAt v c a root child b) := by
  unfold rawIndexFn
  have e:=silentBeta CN (rawIndexAt (v.ren (·+1)) (c.ren (·+1)) (a.ren (·+1)) (root.ren (·+1)) (child.ren (·+1)) (.var 0)) hb
  unfold Term.plug at e
  simp only [rawIndexAtSub,termSubRen,termSubId,Term.sub] at e
  exact e

theorem rawIndexAtRun (v c a root child b : Term) (P : Nat→Nat) (R : Nat→Nat→Nat) (i j : Nat)
    (hv : MaskRep P v) (hc : CmpRep R c) (ha : NumRep i a) (hb : NumRep j b) :
    Silent (rawIndexAt v c a root child b)
      (if containsValue P R i j=0 then rawJLeaf (numeral 0) else if j=i then root else rawChildIndex (.app child b) b) := by
  unfold rawIndexAt
  refine silentTrans (rawChooseLazyRun J _ _ _ ((rawContainsFnRep v c a P R i hv hc ha) j b hb)) ?_
  by_cases h:containsValue P R i j=0
  · simp only [h,ite_true]; exact .refl _
  · simp only [h,ite_false]
    have e:=rawEqZeroRep b a hb ha
    by_cases hj:j=i
    · simp only [hj,ite_true] at e ⊢
      exact rawChooseLazyRun J _ _ _ e
    · simp only [hj,ite_false] at e ⊢
      exact rawChooseLazyRun J _ _ _ e

theorem nodeIndexTerm (valid : Tm g Δ Γ ValidTy) (before : Tm g Δ Γ BeforeTy)
    (tag : Tm g Δ Γ CN) (root : Tm g Δ Γ J) (seed : Tm g Δ Γ L) (child : Tm g Δ Γ ChildTy) :
    (nodeFields valid before tag root seed child).index.term=rawIndexFn valid.term before.term tag.term root.term child.term := by
  change Term.lam CN (rawChooseLazy J (.app ((rawContainsFn valid.term before.term tag.term).ren (·+1)) (.var 0))
    (rawJLeaf (numeral 0)) (rawChooseLazy J (rawEqZero (.var 0) (tag.term.ren (·+1)))
      (root.term.ren (·+1)) (rawChildIndex (.app (child.term.ren (·+1)) (.var 0)) (.var 0)))) = _
  have renSub (t : Term) (r : Nat→Nat) : t.ren r=t.sub (fun i=>.var (r i)) := by
    rw [←termSubRen,termSubId]
  have e : (rawContainsFn valid.term before.term tag.term).ren (·+1) =
      rawContainsFn (valid.term.ren (·+1)) (before.term.ren (·+1)) (tag.term.ren (·+1)) := by
    rw [renSub,rawContainsFnSub,←renSub,←renSub,←renSub]
  rw [e]
  rfl

#print axioms rawChildIndexRead
#print axioms nodeIndexTerm
#print axioms rawIndexAtRun
end NativeLongAsk.IterativeCollapseTerms

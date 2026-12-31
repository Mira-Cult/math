import OrdinalAnalysisAdaptersOrbitPositionsTyped436.GeneratedPackageIndexRelation
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3000000
namespace NativeLongAsk.IterativeCollapseTerms
open IterativeCollapseTypes OrderPotential OrderFormation OrderGradedTyping NativeLazyReceipt
open NativeQuery.NativeSelectedSemantics

theorem rawChildTagSub (u : Term) (σ : Nat→Term) : (rawChildTag u).sub σ=rawChildTag (u.sub σ) := by
  unfold rawChildTag
  simp only [Term.sub]
  rfl

def rawRootChildren (f : Term) : Term := .lam CN
  (rawChildIndex (.app (f.ren (·+1)) (.var 0)) (rawChildTag (.app (f.ren (·+1)) (.var 0))))
def rawCoverChild (c f : Term) : Term := .lam CN (.app (f.ren (·+1)) (.app (c.ren (·+1)) (.var 0)))

theorem rawRootChildrenSub (f : Term) (σ : Nat→Term) : (rawRootChildren f).sub σ=rawRootChildren (f.sub σ) := by
  unfold rawRootChildren
  simp only [Term.sub,rawChildIndexSub,rawChildTagSub,termSubLift,Term.upSub]

theorem rawCoverChildSub (c f : Term) (σ : Nat→Term) : (rawCoverChild c f).sub σ=rawCoverChild (c.sub σ) (f.sub σ) := by
  unfold rawCoverChild
  simp only [Term.sub,termSubLift,Term.upSub]

theorem rawRootChildrenApply (f u : Term) (hu : Value u) :
    Silent (.app (rawRootChildren f) u) (rawChildIndex (.app f u) (rawChildTag (.app f u))) := by
  unfold rawRootChildren
  have e:=silentBeta CN (rawChildIndex (.app (f.ren (·+1)) (.var 0)) (rawChildTag (.app (f.ren (·+1)) (.var 0)))) hu
  unfold Term.plug at e
  simp only [rawChildIndexSub,rawChildTagSub,Term.sub,termSubRen,termSubId] at e
  exact e

theorem rawCoverChildApply (c f u : Term) (hu : Value u) :
    Silent (.app (rawCoverChild c f) u) (.app f (.app c u)) := by
  unfold rawCoverChild
  have e:=silentBeta CN (.app (f.ren (·+1)) (.app (c.ren (·+1)) (.var 0))) hu
  unfold Term.plug at e
  simp only [Term.sub,termSubRen,termSubId] at e
  exact e

theorem rawRootChildrenRep {g : Nat} {P : Nat→Nat} {R : Nat→Nat→Nat} (d : Nat→Decorated) (f : Term)
    (hd : ∀ n,ValidLabels P (d n)) (hf : ∀ n u,NumRep n u→IndexPackage g P R (d n) (.app f u)) :
    ∀ n u,NumRep n u→JRep g (d n) (.app (rawRootChildren f) u) := by
  intro n u hu
  obtain ⟨v,e,hv⟩:=hu
  exact JRep.prefix (silentTrans (silentAppR e (.lam _ _)) (rawRootChildrenApply f v hv.1))
    ((hf n v ⟨v,.refl _,hv⟩).readRoot (hd n))

theorem rawCoverChildRep {g : Nat} {P : Nat→Nat} {R : Nat→Nat→Nat} (d : Nat→Decorated) (q : Nat→Nat) (c f : Term)
    (hc : ∀ n u,NumRep n u→NumRep (q n) (.app c u)) (hf : ∀ n u,NumRep n u→IndexPackage g P R (d n) (.app f u)) :
    ∀ n u,NumRep n u→IndexPackage g P R (d (q n)) (.app (rawCoverChild c f) u) := by
  intro n u hu
  obtain ⟨v,e,hv⟩:=hu
  exact IndexPackage.prefix (silentTrans (silentAppR e (.lam _ _)) (rawCoverChildApply c f v hv.1))
    (hf (q n) (.app c v) (hc n v ⟨v,.refl _,hv⟩))

#print axioms rawRootChildrenRep
#print axioms rawCoverChildRep
end NativeLongAsk.IterativeCollapseTerms

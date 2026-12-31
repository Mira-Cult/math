import OrdinalAnalysisAdaptersOrbitPositionsTyped436.SelectedCollapseZero
import OrdinalAnalysisAdaptersOrbitPositionsTyped436.SelectedNodeHigh
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1500000
universe u
namespace NativeLongAsk.IterativeCollapseTerms
open IterativeCollapseTypes OrderPotential OrderFormation OrderGradedTyping NativeLazyReceipt
open NativeQuery.NativeSelectedSemantics

theorem rawProjectTySub (l : List Ty) (A : Ty) (j : Nat) (t : Term) (f : Nat→Ty) :
    (rawProject l A j t).tySub f = rawProject (l.map (fun a=>a.sub f)) (A.sub f) j (t.tySub f) := by
  unfold rawProject
  simp only [Term.tySub,lamsTySub]

theorem rawPackageFieldSub (P A B : Ty) (i : Nat) (m : Term) (f : Nat→Term) (h : i<12) :
    (rawPackageField P A B i m).sub f = rawPackageField P A B i (m.sub f) := by
  exact rawProjectSub _ _ _ _ _ h

def fieldAt (B : Ty) (i : Nat) (m : Term) : Term := rawPackageField PL L B i m

namespace Abstract
variable {I : Type u} {lt : I→I→Prop} (wf : WellFounded lt) {g : Nat} (sys : RawOccurrences I lt g)
variable [DecidableEq I] [DecidableRel lt]

/-- The narrow concrete package interface for the collapse fold. Every
clause tests a literal field projection or selected constructor on the
actual occurrence package. No assumption about the result of the fold. -/
structure CollapseFields (seed : ∀ j,ClassTree wf j) where
  packageValue : ∀ o, Value (sys.package o)
  seedRep : ∀ (b : I) o,sys.contains o b→∀ k,NumRep (sys.label b) k→
    STree wf sys b (seed b) (.app (fieldAt (.arr CN L) 0 (sys.package o)) k)
  zeroRep : ∀ b o,sys.contains o b→STree wf sys b (ClassTree.zero wf b) (fieldAt L 8 (sys.package o))
  succRep : ∀ b o,sys.contains o b→∀ t x,STree wf sys b t x→
    STree wf sys b (ClassTree.succ wf t) (.app (fieldAt (.arr L L) 7 (sys.package o)) x)
  vecRep : ∀ b o,sys.contains o b→∀ t x,STree wf sys b t x→
    SLocal wf sys b o t (.app (fieldAt (.arr L PL) 2 (sys.package o)) x)
  extractRep : ∀ b o,sys.contains o b→∀ t p k,NumRep (sys.label b) k→SLocal wf sys b o t p→
    STree wf sys b t (.app (.app (fieldAt (arrows [CN,PL] L) 1 (sys.package o)) k) p)
  numRep : ∀ b o,sys.contains o b→∀ (t : Nat→ClassTree wf b) f, Value f→
    (∀ n k,NumRep n k→STree wf sys b (t n) (.app f k))→
    STree wf sys b (ClassTree.num wf t) (.app (fieldAt (.arr (.arr CN L) L) 6 (sys.package o)) f)
  addRep : ∀ b o,sys.contains o b→∀ t u x y,STree wf sys b t x→STree wf sys b u y→
    STree wf sys b (ClassTree.add wf t u) (.app (.app (fieldAt (arrows [L,L] L) 5 (sys.package o)) x) y)
  highRep : ∀ a b o (h : lt b a),sys.contains o a→∀ (t : ClassTree wf b→ClassTree wf a) k f,
    NumRep (sys.label b) k→Value f→(∀ u p,SLocal wf sys b o u p→STree wf sys a (t u) (.app f p))→
    STree wf sys a (ClassTree.high wf h t) (.app (.app (fieldAt (arrows [CN,.arr PL L] L) 3 (sys.package o)) k) f)

/-- Result of the actual collapse fold, at all requested tags. A selected
value witness is part of the function representation, independently of
whether the tag domain has an inhabitant. -/
def CollapseFunctionRep (ts : ∀ j,ClassTree wf j) (r : Term) : Prop :=
  ∃ v,Silent r v ∧ Value v ∧ ∀ j k,NumRep (sys.label j) k→SGlobal wf sys j (ts j) (.app v k)

theorem collapseFunctionPrefix (ts : ∀ j,ClassTree wf j) {r s : Term} (h : Silent r s)
    (hs : CollapseFunctionRep wf sys ts s) : CollapseFunctionRep wf sys ts r := by
  obtain ⟨v,e,hv,k⟩:=hs
  exact ⟨v,silentTrans h e,hv,k⟩

theorem collapseFunctionApply (ts : ∀ j,ClassTree wf j) {r : Term} (hr : CollapseFunctionRep wf sys ts r)
    (j : I) {k : Term} (hk : NumRep (sys.label j) k) : SGlobal wf sys j (ts j) (.app r k) := by
  obtain ⟨v,e,hv,h⟩:=hr
  exact sglobalPrefix wf sys j (ts j) (silentAppL e k) (h j k hk)

theorem oneWSelected (seed : ∀ j,ClassTree wf j) (F : CollapseFields wf sys seed) (j : I) :
    SGlobal wf sys j (ClassTree.one wf j) (oneW (g:=g) (Δ:=[]) (Γ:=[])).term := by
  rw [sglobalEq wf sys]
  refine ⟨_,.refl _,.gen _ _,?_⟩
  intro o ho
  apply slocalPrefix wf sys j o _ (rawOneApply g _ (F.packageValue o))
  apply F.vecRep j o ho
  exact F.succRep j o ho _ _ (F.zeroRep j o ho)

#print axioms oneWSelected
#print axioms collapseFunctionApply
end Abstract
end NativeLongAsk.IterativeCollapseTerms

import OrdinalAnalysisAdaptersOrbitPositionsTyped436.RawDecorateSyntax
import OrdinalAnalysisAdaptersOrbitPositionsTyped436.CanonicalDecorationCover
import OrdinalAnalysisAdaptersOrbitPositionsTyped436.SelectedLConstructors
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option linter.unusedSimpArgs false
namespace NativeLongAsk.IterativeCollapseTerms
open NativeLazyReceipt NativeQuery.NativeSelectedSemantics
open NativeLongAsk.ParametricPR.Typed
open NativeLongAsk.OrderSemantic.OrbitPosition
open Abstract
open ParameterFreeReaders.Buchholz (code uncode code_uncode)
open OrderFormation OrderGradedTyping IterativeCollapseTypes
universe u

theorem CountableShape.zeroOnly {J : Type u} {D : J→Type u} {I : Index} {C : CoherentTags I}
    {a : RawTerm} (h : CountableShape C a (.zero : RawTree J D)) : a=.zero := by cases h;rfl
theorem CountableShape.succOnly {J : Type u} {D : J→Type u} {I : Index} {C : CoherentTags I}
    {a : RawTerm} {t : RawTree J D} (h : CountableShape C a (.succ t)) :
    domain C a=.successor ∧ CountableShape C (branch C a (.num 0)) t := by cases h;exact ⟨‹_›,‹_›⟩
theorem CountableShape.numOnly {J : Type u} {D : J→Type u} {I : Index} {C : CoherentTags I}
    {a : RawTerm} {f : Nat→RawTree J D} (h : CountableShape C a (.num f)) :
    domain C a=.numeric ∧ ∀ n,CountableShape C (branch C a (.num n)) (f n) := by cases h;exact ⟨‹_›,‹_›⟩
theorem CountableShape.highImpossible {J : Type u} {D : J→Type u} {I : Index} {C : CoherentTags I}
    {a : RawTerm} {j : J} {f : D j→RawTree J D} (h : CountableShape C a (.high j f)) : False := by cases h

/-- Folded decoration functions actually evaluate to values before the
answer is inspected. This remains essential on unmatched high shapes. -/
def DecorateAnswerRep {J : Type u} {D : J→Type u} {I : Index} (C : CoherentTags I)
    (e : Encoding I) (S : ImmediateSuccessors C) (q : Nat→Nat→Nat) (wf : WellFounded (@countableBefore I))
    (g : Nat) (tree : RawTree J D) (t : Term) : Prop :=
  ∃ v,Silent t v ∧ Value v ∧ ∀ a : CountablePosition I,CountableShape C a.val tree →
    ∀ n,NumRep (code a.val) n→JRep g (canonicalDecoration C e S q wf a) (.app v n)

theorem decorateAnswerPrefix {J : Type u} {D : J→Type u} {I : Index} {C : CoherentTags I}
    {e : Encoding I} {S : ImmediateSuccessors C} {q : Nat→Nat→Nat} {wf : WellFounded (@countableBefore I)}
    {g : Nat} {tree : RawTree J D} {t u : Term} (h : Silent t u)
    (r : DecorateAnswerRep C e S q wf g tree u) :
    DecorateAnswerRep C e S q wf g tree t := by
  obtain ⟨v,hv,vv,hr⟩:=r
  exact ⟨v,silentTrans h hv,vv,hr⟩

theorem decorateAnswerApply {J : Type u} {D : J→Type u} {I : Index} {C : CoherentTags I}
    {e : Encoding I} {S : ImmediateSuccessors C} {q : Nat→Nat→Nat} {wf : WellFounded (@countableBefore I)}
    {g : Nat} {tree : RawTree J D} {t : Term}
    (r : DecorateAnswerRep C e S q wf g tree t) (a : CountablePosition I)
    (h : CountableShape C a.val tree) (n : Term) (hn : NumRep (code a.val) n) :
    JRep g (canonicalDecoration C e S q wf a) (.app t n) := by
  obtain ⟨v,hv,_,hr⟩:=r
  exact JRep.prefix (silentAppL hv n) (hr a h n hn)

theorem rawDecorateZeroRun (n v : Term) (h : Silent n v) (hv : Value v) :
    Silent (.app rawDecorateZero n) (rawJLeaf (rawSucc v)) := by
  refine silentTrans (silentAppR h (.lam _ _)) ?_
  have e:=silentBeta CN (rawJLeaf (rawSucc (.var 0))) hv
  unfold Term.plug at e
  simp only [rawJLeafSub,rawSuccSub,Term.sub] at e
  exact e

theorem decorateZeroLaw {J : Type u} {D : J→Type u} {I : Index}
    (C : CoherentTags I) (e : Encoding I) (S : ImmediateSuccessors C) (q : Nat→Nat→Nat)
    (wf : WellFounded (@countableBefore I)) (g : Nat) :
    DecorateAnswerRep C e S q wf g (.zero : RawTree J D) rawDecorateZero := by
  refine ⟨_,.refl _,.lam _ _,?_⟩
  intro a h n hn
  rw [canonicalDecorationZero C e S q wf a h.zeroOnly]
  obtain ⟨v,he,hv⟩:=hn
  exact JRep.prefix (rawDecorateZeroRun n v he hv.1) (JRep.rawLeaf _ (rawSuccRep v ⟨v,.refl _,hv⟩))

theorem rawDecorateSuccApply (branch child v : Term) (h : Silent child v) (hv : Value v) :
    Silent (.app (rawDecorateSucc branch) child) (rawDecorateSuccResult branch v) := by
  refine silentTrans (silentAppR h (.lam _ _)) ?_
  have e:=silentBeta DecorateR (rawDecorateSuccResult (branch.ren (·+1)) (.var 0)) hv
  unfold Term.plug at e
  simp only [rawDecorateSuccResultSub,Term.sub,termSubRen,termSubId] at e
  exact e

theorem rawDecorateSuccRun (branch child n v : Term) (h : Silent n v) (hv : Value v) :
    Silent (.app (rawDecorateSuccResult branch child) n)
      (rawJSucc (rawSucc v) (.app child (.app (.app (.app branch v) (NativeLongAsk.numeral 0))
        (NativeLongAsk.numeral 0)))) := by
  refine silentTrans (silentAppR h (.lam _ _)) ?_
  have e:=silentBeta CN (rawJSucc (rawSucc (.var 0))
    (.app (child.ren (·+1)) (.app (.app (.app (branch.ren (·+1)) (.var 0))
      (NativeLongAsk.numeral 0)) (NativeLongAsk.numeral 0)))) hv
  unfold Term.plug at e
  simp only [rawJSuccSub,rawSuccSub,Term.sub,termSubRen,termSubId,canonicalNumeralSub] at e
  exact e

theorem decorateSuccLaw {J : Type u} {D : J→Type u} {I : Index}
    (C : CoherentTags I) (e : Encoding I) (S : ImmediateSuccessors C) (q : Nat→Nat→Nat)
    (wf : WellFounded (@countableBefore I)) (g : Nat) (branch : Term) (hb : BranchTableSemantics C branch)
    (t : RawTree J D) (child : Term) (r : DecorateAnswerRep C e S q wf g t child) :
    DecorateAnswerRep C e S q wf g (.succ t) (.app (rawDecorateSucc branch) child) := by
  obtain ⟨cv,hcv,vcv,rcv⟩:=r
  refine ⟨_,rawDecorateSuccApply branch child cv hcv vcv,.lam _ _,?_⟩
  intro a h n hn
  have hs:=h.succOnly
  rw [canonicalDecorationSucc C e S q wf a hs.1]
  obtain ⟨v,he,hv⟩:=hn
  have nv:NumRep (code a.val) v:=⟨v,.refl _,hv⟩
  have hbranch:=hb a.val (rawLegalLabels _ a.property.1) v nv
  let rawChild:=Term.app (Term.app (Term.app branch v) (NativeLongAsk.numeral 0)) (NativeLongAsk.numeral 0)
  have bnum:NumRep (code (NativeLongAsk.OrderSemantic.OrbitPosition.branch C a.val (.num 0))) rawChild:=branchNumRep hbranch.apply (canonicalNumRep 0)
  exact JRep.prefix (rawDecorateSuccRun branch cv n v he hv.1)
    (JRep.rawSucc _ _ (rawSuccRep v nv) (rcv (succPosition C e a hs.1) hs.2 rawChild bnum))

theorem rawDecorateHighRun (k x v : Term) (hk : Silent k v) (vk : Value v) (hx : Value x) :
    Silent (.app (.app rawDecorateHigh k) x) rawDecorateZero := by
  unfold rawDecorateHigh
  have e:=telescopePending [CN,.arr W DecorateR] [k,x] [v,x] rawDecorateZero rfl
    (.cons hk vk (.cons (.refl _) hx .nil))
  have hs:∀ f : Nat→Term,rawDecorateZero.sub f=rawDecorateZero:=by
    intro f
    simp only [rawDecorateZero,Term.sub,rawJLeafSub,rawSuccSub]
    rfl
  simpa only [apps,lams,hs] using e

theorem decorateHighLaw {J : Type u} {D : J→Type u} {I : Index}
    (C : CoherentTags I) (e : Encoding I) (S : ImmediateSuccessors C) (q : Nat→Nat→Nat)
    (wf : WellFounded (@countableBefore I)) (g : Nat) (j : J) (f : D j→RawTree J D)
    (k x : Term) {n : Nat} (hk : NumRep n k) (hx : Value x) :
    DecorateAnswerRep C e S q wf g (.high j f) (.app (.app rawDecorateHigh k) x) := by
  obtain ⟨v,hv,vr⟩:=hk
  refine ⟨_,rawDecorateHighRun k x v hv vr.1 hx,.lam _ _,?_⟩
  intro a h _ _
  exact False.elim h.highImpossible

#print axioms decorateSuccLaw
#print axioms decorateHighLaw
end NativeLongAsk.IterativeCollapseTerms

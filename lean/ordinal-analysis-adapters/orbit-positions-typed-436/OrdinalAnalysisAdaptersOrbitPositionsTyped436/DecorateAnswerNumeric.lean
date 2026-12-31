import OrdinalAnalysisAdaptersOrbitPositionsTyped436.DecorateAnswerBase
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option linter.unusedSimpArgs false
namespace NativeLongAsk.IterativeCollapseTerms
open NativeLazyReceipt NativeQuery.NativeSelectedSemantics
open NativeLongAsk.ParametricPR.Typed
open NativeLongAsk.OrderSemantic.OrbitPosition
open ClassicalBuchholz.GeneralNumeric
open Abstract
open ParameterFreeReaders.Buchholz (code uncode code_uncode)
open Aperture.Bridge Aperture.Code
open OrderFormation OrderGradedTyping IterativeCollapseTypes
universe u

theorem rawLabelCoverRun (cover t v : Term) (h : Silent t v) (hv : Value v) :
    Silent (.app (rawLabelCover cover) t) (.app cover (rawClosedUnary pred v)) := by
  refine silentTrans (silentAppR h (.lam _ _)) ?_
  have e:=silentBeta CN (.app (cover.ren (·+1)) (rawClosedUnary pred (.var 0))) hv
  unfold Term.plug at e
  simp only [Term.sub,termSubRen,termSubId,rawClosedUnarySub] at e
  exact e

theorem rawLabelCoverRep {I : Index} {C : CoherentTags I} {q : Nat→Nat→Nat} {a : RawTerm}
    {cover : Term} (h : CoverRep C q a cover) :
    MaskRep (fun j=>numericCoverBound C q a (uncode (j-1))) (rawLabelCover cover) := by
  intro j t ht
  obtain ⟨v,hv,vr⟩:=ht
  have r:=rawClosedUnaryRep pred v j ⟨v,.refl _,vr⟩
  rw [runPred] at r
  have rv:NumRep (code (uncode (j-1))) (rawClosedUnary pred v) := by rw [code_uncode];exact r
  exact numRepPrefix (rawLabelCoverRun cover t v hv vr.1) (h.apply (uncode (j-1)) _ rv)

theorem rawDecorateChildRun (bf cf cmp children t v : Term) (h : Silent t v) (hv : Value v) :
    Silent (.app (rawDecorateChild bf cf cmp children) t)
      (.app (.app children (rawNormalizedChild cmp bf cf v)) (.app bf (rawNormalizedChild cmp bf cf v))) := by
  refine silentTrans (silentAppR h (.lam _ _)) ?_
  let k:=rawNormalizedChild (cmp.ren (·+1)) (bf.ren (·+1)) (cf.ren (·+1)) (.var 0)
  have e:=silentBeta CN (.app (.app (children.ren (·+1)) k) (.app (bf.ren (·+1)) k)) hv
  unfold Term.plug at e
  simp only [k,Term.sub,termSubRen,termSubId,rawNormalizedChildSub] at e
  exact e

theorem rawDecorateNumApply (branch cover cmp children : Term) (hv : Value children) :
    Silent (.app (rawDecorateNum branch cover cmp) children) (rawDecorateNumResult branch cover cmp children) := by
  have e:=silentBeta (.arr CN DecorateR) (rawDecorateNumResult (branch.ren (·+1)) (cover.ren (·+1))
    (cmp.ren (·+1)) (.var 0)) hv
  unfold Term.plug at e
  simp only [rawDecorateNumResultSub,Term.sub,termSubRen,termSubId] at e
  exact e

theorem rawDecorateNumRun (branch cover cmp children t v : Term) (he : Silent t v) (hv : Value v) :
    Silent (.app (rawDecorateNumResult branch cover cmp children) t)
      (rawDecorateNumBody branch cover cmp children v) := by
  refine silentTrans (silentAppR he (.lam _ _)) ?_
  let lift:=fun (t:Term)=>t.ren (·+1)
  have e:=silentBeta CN (rawDecorateNumBody (lift branch) (lift cover) (lift cmp) (lift children) (.var 0)) hv
  unfold Term.plug at e
  simp only [lift,rawDecorateNumBodySub,Term.sub,termSubRen,termSubId] at e
  exact e

theorem decorateNumLaw {J : Type u} {D : J→Type u} {I : Index}
    (P : PRIndexPresentation I) (C : CoherentTags I) (e : Encoding I) (S : ImmediateSuccessors C)
    (q : Nat→Nat→Nat) (hq : HasTagCover C q) (wf : WellFounded (@countableBefore I)) (g : Nat)
    (branch cover cmp : Term) (hb : BranchTableSemantics C branch) (hv : CoverTableSemantics C q cover)
    (hc : CmpRep (test (ClassicalBuchholz.GeneralNumeric.comparePR P.cmp)) cmp)
    (f : Nat→RawTree J D) (children : Term) (hchildren : Value children)
    (r : ∀ k v,NumRep k v→DecorateAnswerRep C e S q wf g (f k) (.app children v)) :
    DecorateAnswerRep C e S q wf g (.num f) (.app (rawDecorateNum branch cover cmp) children) := by
  refine ⟨_,rawDecorateNumApply branch cover cmp children hchildren,.lam _ _,?_⟩
  intro a h n hn
  have hs:=h.numOnly
  rw [canonicalDecorationNum C e S q wf a hs.1]
  obtain ⟨v,he,hv'⟩:=hn
  have nv:NumRep (code a.val) v:=⟨v,.refl _,hv'⟩
  apply JRep.prefix (rawDecorateNumRun branch cover cmp children n v he hv'.1)
  unfold rawDecorateNumBody
  let bf:=Term.app (Term.app branch v) (NativeLongAsk.numeral 0)
  let cf:=Term.app cover v
  have hbr:=hb a.val (rawLegalLabels _ a.property.1) v nv
  have hcv:=hv a.val (rawLegalLabels _ a.property.1) hs.1 v nv
  apply JRep.rawLimit _ _ _ (rawSuccRep v nv) (rawLabelCoverRep hcv)
  intro k t ht
  obtain ⟨u,hu,ur⟩:=ht
  have ku:NumRep k u:=⟨u,.refl _,ur⟩
  apply JRep.prefix (rawDecorateChildRun bf cf cmp children t u hu ur.1)
  let j:=normalizedIndex C e S a.val a.property.1 hs.1 k
  let jTerm:=rawNormalizedChild cmp bf cf u
  have hj:NumRep j jTerm:=rawNormalizedLookupRep P C e S q hq cmp branch cover v u hc hb hv
    a.val a.property.1 hs.1 nv k ku
  let childCode:=Term.app bf jTerm
  have hcode:NumRep (code (numPosition C e S a hs.1 k).val) childCode:=
    branchNumRep hbr.apply hj
  exact decorateAnswerApply (r j jTerm hj) (numPosition C e S a hs.1 k) (hs.2 j) childCode hcode

def selectedDecorateAnswer {I : Type u} {lt : I→I→Prop}
    (wf : WellFounded lt) (g : Nat) (sys : RawOccurrences I lt g) [DecidableEq I] [DecidableRel lt]
    (b : I) {K : Index} (P : PRIndexPresentation K) (C : CoherentTags K) (e : Encoding K) (S : ImmediateSuccessors C)
    (q : Nat→Nat→Nat) (hq : HasTagCover C q) (cw : WellFounded (@countableBefore K))
    (branch cover cmp : Term) (hb : BranchTableSemantics C branch) (hv : CoverTableSemantics C q cover)
    (hc : CmpRep (test (ClassicalBuchholz.GeneralNumeric.comparePR P.cmp)) cmp) :
    LAnswer wf sys b (fun c _=>SGlobal wf sys c) DecorateR where
  kind := decorateRG g []
  zero := rawDecorateZero
  succ := rawDecorateSucc branch
  num := rawDecorateNum branch cover cmp
  high := rawDecorateHigh
  zeroV := rawDecorateZero
  succV := rawDecorateSucc branch
  numV := rawDecorateNum branch cover cmp
  highV := rawDecorateHigh
  zeroEval := .refl _
  succEval := .refl _
  numEval := .refl _
  highEval := .refl _
  zeroValue := .lam _ _
  succValue := .lam _ _
  numValue := .lam _ _
  highValue := .lam _ _
  rep := DecorateAnswerRep C e S q cw g
  closePrefix := decorateAnswerPrefix
  zeroLaw := decorateZeroLaw C e S q cw g
  succLaw := decorateSuccLaw C e S q cw g branch hb
  numLaw := decorateNumLaw P C e S q hq cw g branch cover cmp hb hv hc
  highLaw := fun c f k x hk hx _=>decorateHighLaw (J:={c:I // lt c b}) (D:=fun c=>ClassTree wf c.val) C e S q cw g c f k x hk hx

theorem decorateRawRep {I : Type u} {lt : I→I→Prop}
    (wf : WellFounded lt) (g : Nat) (sys : RawOccurrences I lt g) [DecidableEq I] [DecidableRel lt]
    (b : I) (t : ClassTree wf b) (x : Tm g [] [] L) (hr : STree wf sys b t x.term)
    {K : Index} (P : PRIndexPresentation K) (C : CoherentTags K) (e : Encoding K) (S : ImmediateSuccessors C)
    (q : Nat→Nat→Nat) (hq : HasTagCover C q) (cw : WellFounded (@countableBefore K))
    (branch : Tm g [] [] BranchTable) (cover : Tm g [] [] CoverTable) (cmp : Tm g [] [] CTy)
    (hb : BranchTableSemantics C branch.term) (hv : CoverTableSemantics C q cover.term)
    (hc : CmpRep (test (ClassicalBuchholz.GeneralNumeric.comparePR P.cmp)) cmp.term)
    (a : CountablePosition K) (hs : CountableShape C a.val (t.unroll wf))
    (raw : Term) (hn : NumRep (code a.val) raw) :
    JRep g (canonicalDecoration C e S q cw a) (.app (decorateRaw x branch cover cmp).term raw) := by
  let h:=selectedDecorateAnswer wf g sys b P C e S q hq cw branch.term cover.term cmp.term hb hv hc
  have hf:=streeFold wf sys b t x.term hr h
  change DecorateAnswerRep C e S q cw g (t.unroll wf) (rawDecorate x.term branch.term cover.term cmp.term) at hf
  rw [rawDecorateExact]
  exact decorateAnswerApply hf a hs raw hn

#print axioms decorateNumLaw
#print axioms decorateRawRep
end NativeLongAsk.IterativeCollapseTerms

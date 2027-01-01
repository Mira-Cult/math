import OrdinalAnalysisAdaptersOrbitPositionsTyped436.RawCollapseAtSub
import OrdinalAnalysisAdaptersOrbitPositionsTyped436.CollapsedLookupProofs
import OrdinalAnalysisAdaptersOrbitPositionsTyped436.SelectedClassReclass
import OrdinalAnalysisAdaptersOrbitPositionsTyped436.RawDomainSemantics
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2500000
set_option linter.unusedSimpArgs false
namespace NativeLongAsk.IterativeCollapseTerms
open NativeLongAsk.OrderSemantic.OrbitPosition
open NativeLongAsk.ParametricPR.Typed
open IterativeCollapseTypes OrderPotential OrderFormation OrderGradedTyping NativeLazyReceipt
open NativeQuery.NativeSelectedSemantics
open ParameterFreeReaders.Buchholz (code uncode code_uncode uncode_code code_arg_lt code_tail_lt)
open Aperture.Bridge Aperture.Code
open Abstract
variable {I : Index} (C : CoherentTags I) (wf : WellFounded (@beforeTag I)) (e : Encoding I) (G : GreatestTag I)
variable {g : Nat} (sys : RawOccurrences (Tags I) beforeTag g)

/-- A row of the finite actual course table is interpreted in every
class containing its *outer* tags. Nested arguments may have larger
classes and are interpreted at the greatest label. -/
def AllClassRep (t : RawTerm) (x : Term) : Prop := ∀ (b : Tags I),Abstract.OuterBound (I:=I) b.val t→
  STree wf sys b (interpRaw C wf e G b t) x

theorem allClassAnswer (t : RawTerm) (ht : rawLabels I t) (x : Term) (r : AllClassRep C wf e G sys t x) :
    AnswerRep (AllClassRep C wf e G sys) t x := by
  let top : Tags I:=⟨I.top,G.valid⟩
  have R:=r top (labelsOuterTop G t ht)
  obtain ⟨v,ev,vv,_⟩:=(streeEq wf sys top _ _).mp R
  refine ⟨v,ev,vv,?_⟩
  intro b hb
  exact streeAfter wf sys b _ ev (r b hb)

theorem answerClass (t : RawTerm) (x : Term) (r : AnswerRep (AllClassRep C wf e G sys) t x)
    (b : Tags I) (hb : Abstract.OuterBound (I:=I) b.val t) : STree wf sys b (interpRaw C wf e G b t) x := by
  obtain ⟨v,ev,vv,vr⟩:=r
  exact streePrefix wf sys b _ ev (vr b hb)

theorem finiteClassRow (F : CollapseFields wf sys (seedFamily C wf e)) (P : HighPackRep wf sys) (Laws : LiftPackageRep wf sys)
    (c : Tm g [] [] CTy) (hc : TagCompareRep sys c.term) (labelExact : ∀ i,sys.label i=i.val)
    (u : Tm g [] [] U) (o : sys.Occ) (hu : Silent u.term (rawUPack (sys.package o))) (ho : ∀ j,sys.contains o j)
    (t : RawTerm) (ht : rawLabels I t) (n tab : Term) (hn : NumRep (code t) n)
    (hTab : PartialLookupRep (AllClassRep C wf e G sys) (fun i=>rawLabels I (uncode i)) uncode (code t) tab) :
    AnswerRep (AllClassRep C wf e G sys) t (rawTreeEntryTerm g u.term c.term n tab) := by
  apply allClassAnswer C wf e G sys t ht
  intro b hb
  cases t with
  | zero=>
    unfold rawTreeEntryTerm
    have ch:=rawChooseLazyRun L n rawLZero (rawLAdd (rawCollapseAt g u.term c.term (rawClosedUnary nodeTagPR n) (.app tab (rawClosedUnary nodeArgPR n))) (.app tab (rawClosedUnary nodeTailPR n))) hn
    simp only [ParameterFreeReaders.Buchholz.code,ite_true] at ch
    exact streePrefix wf sys b _ ch (srepZero wf sys b)
  | cons i a t=>
    let jterm:=rawClosedUnary nodeTagPR n
    let aterm:=rawClosedUnary nodeArgPR n
    let tterm:=rawClosedUnary nodeTailPR n
    have codes:=rawNodeTags i a t
    have hj:=rawClosedUnaryRep nodeTagPR n _ hn
    have ha:=rawClosedUnaryRep nodeArgPR n _ hn
    have ht':=rawClosedUnaryRep nodeTailPR n _ hn
    rw [codes.1] at hj
    rw [codes.2.1] at ha
    rw [codes.2.2] at ht'
    have nz:code (.cons i a t)≠0:=by simp [ParameterFreeReaders.Buchholz.code]
    have ch:=rawChooseLazyRun L n rawLZero (rawLAdd (rawCollapseAt g u.term c.term jterm (.app tab aterm)) (.app tab tterm)) hn
    rw [ite_eq_right nz] at ch
    apply streePrefix wf sys b _ ch
    let z : Tags I:=⟨i,ht.1⟩
    have hz : z=b∨beforeTag z b:=by
      rcases hb.1 with eq|lt
      · exact .inl (Subtype.ext eq)
      · exact .inr lt
    have ra:=hTab.2 (code a) (code_arg_lt _ _ _) (by simpa [uncode_code] using ht.2.1) aterm ha
    have rt:=hTab.2 (code t) (code_tail_lt _ _ _) (by simpa [uncode_code] using ht.2.2) tterm ht'
    rw [uncode_code] at ra rt
    let top : Tags I:=⟨I.top,G.valid⟩
    have atTop:=answerClass C wf e G sys a _ ra top (labelsOuterTop G a ht.2.1)
    have tailRep:=answerClass C wf e G sys t _ rt b hb.2
    have hNum : NumRep (sys.label z) jterm:=by rw [labelExact z];exact hj
    have collapsed:=rawCollapseAtSelected wf sys (seedFamily C wf e) F P Laws c hc u.term o hu top z (ho z) _ _ jterm atTop hNum
    have reclassed:=selectedReclass wf sys (classInc e hz) _ _ collapsed
    rw [interpRaw,dite_eq_left ht.1,dite_eq_left hz]
    exact selectedAddRep wf sys _ _ _ _ reclassed tailRep

theorem finiteClassStep (F : CollapseFields wf sys (seedFamily C wf e)) (P : HighPackRep wf sys) (Laws : LiftPackageRep wf sys)
    (c : Tm g [] [] CTy) (hc : TagCompareRep sys c.term) (labelExact : ∀ i,sys.label i=i.val)
    (u : Tm g [] [] U) (o : sys.Occ) (hu : Silent u.term (rawUPack (sys.package o))) (ho : ∀ j,sys.contains o j)
    (i : Nat) (n tab : Term) (vi : rawLabels I (uncode i)) (hn : NumRep i n)
    (hTab : PartialLookupRep (AllClassRep C wf e G sys) (fun i=>rawLabels I (uncode i)) uncode i tab) :
    AnswerRep (AllClassRep C wf e G sys) (uncode i) (.app (.app (finiteRawStep u c).term n) tab) := by
  obtain ⟨nv,ne,nvv⟩:=hn
  obtain ⟨tv,te,tvv⟩:=hTab.1
  have hnv:NumRep (code (uncode i)) nv:=by rw [code_uncode];exact ⟨nv,.refl _,nvv⟩
  have ht : PartialLookupRep (AllClassRep C wf e G sys) (fun i=>rawLabels I (uncode i)) uncode (code (uncode i)) tv:=by
    rw [code_uncode];exact partialLookupAfter te hTab
  have r:=finiteClassRow C wf e G sys F P Laws c hc labelExact u o hu ho (uncode i) vi nv tv hnv ht
  rw [finiteRawStepTerm]
  have er:=telescopePending [CN,.arr CN L] [n,tab] [nv,tv]
    (rawTreeEntryTerm g u.term c.term (.var 1) (.var 0)) rfl (.cons ne nvv.1 (.cons te tvv .nil))
  apply answerPrefix (by
    simpa only [apps,lams,rawTreeEntrySubClosed,List.reverse_cons,List.reverse_nil,List.nil_append,Term.sub,env] using er)
  exact r

theorem finiteClassCourse (F : CollapseFields wf sys (seedFamily C wf e)) (P : HighPackRep wf sys) (Laws : LiftPackageRep wf sys)
    (c : Tm g [] [] CTy) (hc : TagCompareRep sys c.term) (labelExact : ∀ i,sys.label i=i.val)
    (u : Tm g [] [] U) (o : sys.Occ) (hu : Silent u.term (rawUPack (sys.package o))) (ho : ∀ j,sys.contains o j)
    (t : RawTerm) (ht : rawLabels I t) (n : Term) (hn : NumRep (code t) n) (b : Tags I)
    (hb : Abstract.OuterBound (I:=I) b.val t) : STree wf sys b (interpRaw C wf e G b t)
      (rawCourseAt L rawLZero (finiteRawStep u c).term n) := by
  have r:=rawCourseAtAdmissibleRep (R:=AllClassRep C wf e G sys) (valid:=fun i=>rawLabels I (uncode i))
    (f:=uncode) L rawLZero (finiteRawStep u c).term n (code t) hn (by simpa [uncode_code] using ht)
    (finiteClassStep C wf e G sys F P Laws c hc labelExact u o hu ho)
  rw [uncode_code] at r
  exact answerClass C wf e G sys t _ r b hb

theorem finiteClassRuntimeOfFields (F : CollapseFields wf sys (seedFamily C wf e)) (P : HighPackRep wf sys) (Laws : LiftPackageRep wf sys)
    (c : Tm g [] [] CTy) (hc : TagCompareRep sys c.term) (labelExact : ∀ i,sys.label i=i.val)
    (u : Tm g [] [] U) (o : sys.Occ) (hu : Silent u.term (rawUPack (sys.package o))) (ho : ∀ j,sys.contains o j) :
    FiniteClassRuntime C wf e G g sys (finiteRawStep u c).term := by
  intro a n hn
  exact finiteClassCourse C wf e G sys F P Laws c hc labelExact u o hu ho a.val
    (rawLegalLabels _ a.property.1) n hn ⟨I.bottom,C.bottomValid⟩ (countableBound e a.val a.property.1 a.property.2)

#print axioms finiteClassRow
#print axioms finiteClassStep
#print axioms finiteClassRuntimeOfFields
end NativeLongAsk.IterativeCollapseTerms

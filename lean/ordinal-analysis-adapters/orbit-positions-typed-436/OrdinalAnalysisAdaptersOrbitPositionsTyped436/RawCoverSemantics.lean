import OrdinalAnalysisAdaptersOrbitPositionsTyped436.RawCoverSyntax
import OrdinalAnalysisAdaptersOrbitPositionsTyped436.RawBranchSemantics
import OrdinalAnalysisAdaptersOrbitPositionsTyped436.RawBranchNumeric
import OrdinalAnalysisAdaptersOrbitPositionsTyped436.RawDomainTableSemantics
import OrdinalAnalysisAdaptersOrbitPositions436.ExplicitNumericCover
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option linter.unusedSimpArgs false
set_option backward.isDefEq.respectTransparency false
namespace NativeLongAsk.IterativeCollapseTerms
open NativeLazyReceipt NativeQuery.NativeSelectedSemantics
open NativeLongAsk.ParametricPR.Typed
open NativeLongAsk.OrderSemantic.OrbitPosition
open ParameterFreeReaders.Buchholz (code uncode uncode_code code_uncode code_arg_lt code_tail_lt)
open Aperture.Bridge Aperture.Code

def CoverValue {I : Index} (C : CoherentTags I) (q : Nat→Nat→Nat) (a : RawTerm) (f : Term) : Prop :=
  ∀ d t,NumRep (code d) t→NumRep (numericCoverBound C q a d) (.app f t)
def CoverRep {I : Index} (C : CoherentTags I) (q : Nat→Nat→Nat) (a : RawTerm) (f : Term) : Prop :=
  AnswerRep (CoverValue C q) a f

theorem CoverRep.apply {I : Index} {C : CoherentTags I} {q : Nat→Nat→Nat} {a : RawTerm} {t : Term}
    (h : CoverRep C q a t) : CoverValue C q a t := by
  obtain ⟨u,hu,_,hr⟩:=h
  intro d v hv
  exact numRepPrefix (silentAppL hu v) (hr d v hv)

theorem rawCodeInj {a b : RawTerm} (h : code a=code b) : a=b := by
  have eq:=congrArg uncode h
  simpa [uncode_code] using eq

theorem rawCoverBodyRep {I : Index} (C : CoherentTags I) (q : Nat→Nat→Nat)
    (g : Nat) (idx domains n tab t : Term) (a d : RawTerm)
    (ha : rawLabels I a) (hd : domain C a=.numeric)
    (hn : NumRep (code a) n) (ht : NumRep (code d) t)
    (hi : IndexDescRep C q g idx) (hdm : DomainTableRep C domains)
    (htab : PartialLookupRep (CoverValue C q)
      (fun i=>rawLabels I (uncode i) ∧ domain C (uncode i)=.numeric) uncode (code a) tab) :
    NumRep (numericCoverBound C q a d) (rawCoverBody g idx domains n tab t) := by
  cases a with
  | zero=>cases hd
  | cons i x s=>
    let atag:=rawClosedUnary nodeTagPR n
    let aarg:=rawClosedUnary nodeArgPR n
    let atail:=rawClosedUnary nodeTailPR n
    have codes:=rawNodeTags i x s
    have htag:=rawClosedUnaryRep nodeTagPR n _ hn
    have harg:=rawClosedUnaryRep nodeArgPR n _ hn
    have htail:=rawClosedUnaryRep nodeTailPR n _ hn
    rw [codes.1] at htag
    rw [codes.2.1] at harg
    rw [codes.2.2] at htail
    have hpos:code (.cons i x s)≠0:=by simp [ParameterFreeReaders.Buchholz.code]
    unfold rawCoverBody
    apply chooseNumNonzero hn hpos
    cases d with
    | zero=>
      apply chooseNumZero ht
      cases s with
      | cons j y z=>simp [numericCoverBound];exact canonicalNumRep 0
      | zero=>
        cases x <;> simp [numericCoverBound] <;> exact canonicalNumRep 0
    | cons j y z=>
      let dtag:=rawClosedUnary nodeTagPR t
      let darg:=rawClosedUnary nodeArgPR t
      let dtail:=rawClosedUnary nodeTailPR t
      have dcode:=rawNodeTags j y z
      have hj:=rawClosedUnaryRep nodeTagPR t _ ht
      have hy:=rawClosedUnaryRep nodeArgPR t _ ht
      have hz:=rawClosedUnaryRep nodeTailPR t _ ht
      rw [dcode.1] at hj
      rw [dcode.2.1] at hy
      rw [dcode.2.2] at hz
      have dp:code (.cons j y z)≠0:=by simp [ParameterFreeReaders.Buchholz.code]
      apply chooseNumNonzero ht dp
      cases s with
      | cons k b s=>
        have sp:code (.cons k b s)≠0:=by simp [ParameterFreeReaders.Buchholz.code]
        apply chooseNumNonzero htail sp
        apply eqNumChoose hj htag
        · intro e
          apply eqNumChoose hy harg
          · intro ee
            have eqxy:y=x:=rawCodeInj ee
            have hs:=htab.2 (code (.cons k b s)) (code_tail_lt _ _ _)
              (by simpa [uncode_code,domain] using And.intro ha.2.2 hd) atail htail
            have r:CoverRep C q (.cons k b s) (.app tab atail):=by simpa [uncode_code,CoverRep] using hs
            simpa [numericCoverBound,e,eqxy] using r.apply z dtail hz
          · intro ee
            have ne:y≠x:=fun h=>ee (congrArg ParameterFreeReaders.Buchholz.code h)
            simp [numericCoverBound,e,ne]
            exact canonicalNumRep 0
        · intro e
          simp [numericCoverBound,e]
          exact canonicalNumRep 0
      | zero=>
        apply chooseNumZero htail
        cases x with
        | zero=>
          apply chooseNumZero harg
          obtain ⟨d,hm,hr⟩:=hi i ha.1 atag htag
          have fields:=hr.fields
          cases e:C.kind i with
          | zero=>simp [domain,e] at hd
          | succ μ=>simp [domain,e] at hd
          | limit f=>
            have h:d.kindCode=2 ∧ d.childCode=f ∧ d.coverCode=q i:=by simpa [DescriptorMatches,e] using hm.2
            have cv:=fields.2.2.2.2
            rw [h.2.2] at cv
            simpa [numericCoverBound] using cv j dtag hj
        | cons k b s=>
          have xp:code (.cons k b s)≠0:=by simp [ParameterFreeReaders.Buchholz.code]
          apply chooseNumNonzero harg xp
          apply eqNumChoose hj htag
          · intro e
            let x:=ParameterFreeReaders.Buchholz.Term.cons k b s
            let dd:=domain C x
            have dh:=hdm x ha.2.1 aarg harg
            have hkind:=rawFstNumRep (domainRepPair dh)
            change NumRep (domainKindCode dd) _ at hkind
            cases hdd:dd with
            | empty=>
              rw [hdd] at hkind
              simp only [domainKindCode] at hkind
              apply eqNumChoose hkind (canonicalNumRep 0)
              · intro _;simp [numericCoverBound,e,dd,x,hdd];exact canonicalNumRep 0
              · intro hne;exact False.elim (hne rfl)
            | successor=>
              rw [hdd] at hkind
              simp only [domainKindCode] at hkind
              apply eqNumChoose hkind (canonicalNumRep 0)
              · intro he;omega
              · intro _
                apply eqNumChoose hkind (canonicalNumRep 1)
                · intro _
                  simpa [numericCoverBound,e,dd,x,hdd] using ht
                · intro hne;exact False.elim (hne rfl)
            | numeric=>
              rw [hdd] at hkind
              simp only [domainKindCode] at hkind
              apply eqNumChoose hkind (canonicalNumRep 0)
              · intro he;omega
              · intro _
                apply eqNumChoose hkind (canonicalNumRep 1)
                · intro he;omega
                · intro _
                  apply eqNumChoose hkind (canonicalNumRep 2)
                  · intro _
                    have h:=htab.2 (code x) (code_arg_lt _ _ _)
                      (by simpa [uncode_code,dd] using And.intro ha.2.1 hdd) aarg harg
                    have r:CoverRep C q x (.app tab aarg):=by simpa [uncode_code,CoverRep] using h
                    simpa [numericCoverBound,e,dd,x,hdd] using r.apply y darg hy
                  · intro hne;exact False.elim (hne rfl)
            | high μ=>
              rw [hdd] at hkind
              simp only [domainKindCode] at hkind
              apply eqNumChoose hkind (canonicalNumRep 0)
              · intro he;omega
              · intro _
                apply eqNumChoose hkind (canonicalNumRep 1)
                · intro he;omega
                · intro _
                  apply eqNumChoose hkind (canonicalNumRep 2)
                  · intro he;omega
                  · intro _
                    simpa [numericCoverBound,e,dd,x,hdd] using rawSuccRep darg hy
          · intro e
            simp [numericCoverBound,e]
            exact canonicalNumRep 0

#print axioms rawCoverBodyRep
end NativeLongAsk.IterativeCollapseTerms

import OrdinalAnalysisAdaptersOrbitPositionsTyped436.RawCoverSemantics
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option linter.unusedSimpArgs false
namespace NativeLongAsk.IterativeCollapseTerms
open NativeLazyReceipt NativeQuery.NativeSelectedSemantics
open NativeLongAsk.ParametricPR.Typed
open NativeLongAsk.OrderSemantic.OrbitPosition
open ParameterFreeReaders.Buchholz (code uncode uncode_code code_uncode)
open OrderFormation OrderGradedTyping IterativeCollapseTypes
variable {g : Nat} {Δ : List Kind} {Γ : List Ty}

theorem rawCoverEntryRun (g : Nat) (idx domains n tab t v : Term) (h : Silent t v) (hv : Value v) :
    Silent (.app (rawCoverEntry g idx domains n tab) t)
      (rawCoverBody g idx domains n tab v) := by
  unfold rawCoverEntry
  refine silentTrans (silentAppR h (.lam _ _)) ?_
  have e:=silentBeta CN (rawCoverBody g (idx.ren (·+1)) (domains.ren (·+1))
    (n.ren (·+1)) (tab.ren (·+1)) (.var 0)) hv
  unfold Term.plug at e
  simp only [rawCoverBodySub,Term.sub,termSubRen,termSubId] at e
  exact e

theorem rawCoverEntryRep {I : Index} (C : CoherentTags I) (q : Nat→Nat→Nat)
    (g : Nat) (idx domains n tab : Term) (a : RawTerm)
    (ha : rawLabels I a) (hd : domain C a=.numeric) (hn : NumRep (code a) n)
    (hi : IndexDescRep C q g idx) (hdm : DomainTableRep C domains)
    (htab : PartialLookupRep (CoverValue C q)
      (fun i=>rawLabels I (uncode i) ∧ domain C (uncode i)=.numeric) uncode (code a) tab) :
    CoverRep C q a (rawCoverEntry g idx domains n tab) := by
  refine ⟨_,.refl _,.lam _ _,?_⟩
  intro d t ht
  obtain ⟨v,hv,vr⟩:=ht
  exact numRepPrefix (rawCoverEntryRun g idx domains n tab t v hv vr.1)
    (rawCoverBodyRep C q g idx domains n tab v a d ha hd hn ⟨v,.refl _,vr⟩ hi hdm htab)

theorem rawCoverStepRun (g : Nat) (idx domains n tab nv tv : Term)
    (hn : Silent n nv) (vn : Value nv) (ht : Silent tab tv) (vt : Value tv) :
    Silent (.app (.app (rawCoverStep g idx domains) n) tab)
      (rawCoverEntry g idx domains nv tv) := by
  unfold rawCoverStep
  let lift:=fun (t:Term)=>(t.ren (·+1)).ren (·+1)
  have e:=telescopePending [CN,CoverTable] [n,tab] [nv,tv]
    (rawCoverEntry g (lift idx) (lift domains) (.var 1) (.var 0))
    rfl (.cons hn vn (.cons ht vt .nil))
  simp only [lift,apps,lams,rawCoverEntrySub,Term.sub,termSubRen,termSubId,env,List.reverse_cons,
    List.reverse_nil,List.nil_append,List.cons_append] at e
  exact e

theorem rawCoverStepRep {I : Index} (C : CoherentTags I) (q : Nat→Nat→Nat)
    (g : Nat) (idx domains : Term) (hi : IndexDescRep C q g idx) (hdm : DomainTableRep C domains)
    (i : Nat) (n tab : Term) (vi : rawLabels I (uncode i) ∧ domain C (uncode i)=.numeric) (hn : NumRep i n)
    (ht : PartialLookupRep (CoverValue C q) (fun j=>rawLabels I (uncode j) ∧ domain C (uncode j)=.numeric)
      uncode i tab) :
    CoverRep C q (uncode i) (.app (.app (rawCoverStep g idx domains) n) tab) := by
  obtain ⟨nv,hnv,vn⟩:=hn
  obtain ⟨tv,htv,vt⟩:=ht.1
  have hn' : NumRep (code (uncode i)) nv := by rw [code_uncode];exact ⟨nv,.refl _,vn⟩
  have ht' : PartialLookupRep (CoverValue C q) (fun j=>rawLabels I (uncode j) ∧ domain C (uncode j)=.numeric)
      uncode (code (uncode i)) tv := by
    rw [code_uncode]
    exact partialLookupAfter htv ht
  exact answerPrefix (rawCoverStepRun g idx domains n tab nv tv hnv vn.1 htv vt)
    (rawCoverEntryRep C q g idx domains nv tv (uncode i) vi.1 vi.2 hn' hi hdm ht')

theorem rawCoverTableRun (g : Nat) (idx domains n v : Term) (h : Silent n v) (hv : Value v) :
    Silent (.app (rawCoverTable g idx domains) n)
      (rawCourseAt CoverFn (Term.lam CN (NativeLongAsk.numeral 0)) (rawCoverStep g idx domains) v) := by
  unfold rawCoverTable
  refine silentTrans (silentAppR h (.lam _ _)) ?_
  have e:=silentBeta CN (rawCourseAt CoverFn (Term.lam CN (NativeLongAsk.numeral 0))
      ((rawCoverStep g idx domains).ren (·+1)) (.var 0)) hv
  unfold Term.plug at e
  simp only [rawCourseAtSub,Term.sub,termSubRen,termSubId,canonicalNumeralSub] at e
  exact e

theorem rawCoverTableRep {I : Index} (C : CoherentTags I) (q : Nat→Nat→Nat)
    (g : Nat) (idx domains : Term) (hi : IndexDescRep C q g idx) (hdm : DomainTableRep C domains)
    (a : RawTerm) (ha : rawLabels I a) (hd : domain C a=.numeric) (n : Term) (hn : NumRep (code a) n) :
    CoverRep C q a (.app (rawCoverTable g idx domains) n) := by
  obtain ⟨v,hnv,hv⟩:=hn
  apply answerPrefix (rawCoverTableRun g idx domains n v hnv hv.1)
  have h:=rawCourseAtAdmissibleRep (R:=CoverValue C q)
    (valid:=fun i=>rawLabels I (uncode i) ∧ domain C (uncode i)=.numeric)
    (f:=uncode) CoverFn (Term.lam CN (NativeLongAsk.numeral 0)) (rawCoverStep g idx domains) v (code a)
    ⟨v,.refl _,hv⟩ (by simpa [uncode_code] using And.intro ha hd)
    (rawCoverStepRep C q g idx domains hi hdm)
  simpa [uncode_code,CoverRep] using h

theorem coverTableRep {I : Index} (C : CoherentTags I) (q : Nat→Nat→Nat)
    (idx : Tm g Δ Γ IndexFn) (domains : Tm g Δ Γ DomainFn)
    (hi : IndexDescRep C q g idx.term) (hdm : DomainTableRep C domains.term)
    (a : RawTerm) (ha : rawLabels I a) (hd : domain C a=.numeric) (n : Term) (hn : NumRep (code a) n) :
    CoverRep C q a (.app (coverTable idx domains).term n) := by
  rw [rawCoverTableExact]
  exact rawCoverTableRep C q g idx.term domains.term hi hdm a ha hd n hn

#print axioms coverTableRep
end NativeLongAsk.IterativeCollapseTerms

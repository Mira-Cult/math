import OrdinalAnalysisAdaptersOrbitPositionsTyped436.RawDomainSemantics
set_option autoImplicit false
namespace NativeLongAsk.IterativeCollapseTerms
open NativeLazyReceipt NativeQuery.NativeSelectedSemantics
open NativeLongAsk.ParametricPR.Typed
open NativeLongAsk.OrderSemantic.OrbitPosition
open ParameterFreeReaders.Buchholz (code uncode uncode_code code_uncode)
open OrderFormation OrderGradedTyping IterativeCollapseTypes
variable {g : Nat} {Δ : List Kind} {Γ : List Ty}

theorem rawDomainStepRun (g : Nat) (idx cmp n tab nv tv : Term)
    (hn : Silent n nv) (vn : Value nv) (ht : Silent tab tv) (vt : Value tv) :
    Silent (.app (.app (rawDomainStep g idx cmp) n) tab) (rawDomainEntry g idx cmp nv tv) := by
  unfold rawDomainStep
  have e:=telescopePending [CN,DomainFn] [n,tab] [nv,tv]
    (rawDomainEntry g ((idx.ren (·+1)).ren (·+1))
      ((cmp.ren (·+1)).ren (·+1)) (.var 1) (.var 0)) rfl (.cons hn vn (.cons ht vt .nil))
  simp only [apps,lams,rawDomainEntrySub,Term.sub,termSubRen,termSubId,env,List.reverse_cons,
    List.reverse_nil,List.nil_append,List.cons_append] at e
  exact e

theorem rawDomainStepRep {I : Index} (C : CoherentTags I) (q : Nat→Nat→Nat)
    (g : Nat) (idx cmp : Term) (hi : IndexDescRep C q g idx) (hc : IndexCmpRep I cmp)
    (i : Nat) (n tab : Term) (vi : rawLabels I (uncode i)) (hn : NumRep i n)
    (ht : PartialLookupRep DomainValue (fun j=>rawLabels I (uncode j)) (fun j=>domain C (uncode j)) i tab) :
    DomainRep (domain C (uncode i)) (.app (.app (rawDomainStep g idx cmp) n) tab) := by
  obtain ⟨nv,hnv,vn⟩:=hn
  obtain ⟨tv,htv,vt⟩:=ht.1
  have hn' : NumRep (code (uncode i)) nv := by rw [code_uncode];exact ⟨nv,.refl _,vn⟩
  have ht' : PartialLookupRep DomainValue (fun j=>rawLabels I (uncode j))
      (fun j=>domain C (uncode j)) (code (uncode i)) tv := by
    rw [code_uncode]
    exact partialLookupAfter htv ht
  exact answerPrefix (rawDomainStepRun g idx cmp n tab nv tv hnv vn.1 htv vt)
    (rawDomainEntryRep C q g idx cmp nv tv (uncode i) vi hn' hi hc ht')

theorem rawDomainTableRun (g : Nat) (idx cmp n v : Term) (h : Silent n v) (hv : Value v) :
    Silent (.app (rawDomainTable g idx cmp) n)
      (rawCourseAt DomainPair rawDomainEmpty (rawDomainStep g idx cmp) v) := by
  unfold rawDomainTable
  refine silentTrans (silentAppR h (.lam _ _)) ?_
  have e:=silentBeta CN (rawCourseAt DomainPair rawDomainEmpty
      ((rawDomainStep g idx cmp).ren (·+1)) (.var 0)) hv
  unfold Term.plug at e
  simp only [rawCourseAtSub,Term.sub,termSubRen,termSubId,rawDomainEmpty,rawPairCN,
    rawPairSub,canonicalNumeralSub] at e
  exact e

theorem rawDomainTableRep {I : Index} (C : CoherentTags I) (q : Nat→Nat→Nat)
    (g : Nat) (idx cmp : Term) (hi : IndexDescRep C q g idx) (hc : IndexCmpRep I cmp)
    (a : RawTerm) (ha : rawLabels I a) (n : Term) (hn : NumRep (code a) n) :
    DomainRep (domain C a) (.app (rawDomainTable g idx cmp) n) := by
  obtain ⟨v,hnv,hv⟩:=hn
  apply answerPrefix (rawDomainTableRun g idx cmp n v hnv hv.1)
  have h:=rawCourseAtAdmissibleRep (R:=DomainValue) (valid:=fun i=>rawLabels I (uncode i))
    (f:=fun i=>domain C (uncode i)) DomainPair rawDomainEmpty (rawDomainStep g idx cmp) v (code a)
    ⟨v,.refl _,hv⟩ (by simpa [uncode_code] using ha)
    (rawDomainStepRep C q g idx cmp hi hc)
  simpa [uncode_code,DomainRep] using h

theorem domainTableRep {I : Index} (C : CoherentTags I) (q : Nat→Nat→Nat)
    (idx : Tm g Δ Γ IndexFn) (cmp : Tm g Δ Γ CTy)
    (hi : IndexDescRep C q g idx.term) (hc : IndexCmpRep I cmp.term)
    (a : RawTerm) (ha : rawLabels I a) (n : Term) (hn : NumRep (code a) n) :
    DomainRep (domain C a) (.app (domainTable idx cmp).term n) := by
  rw [rawDomainTableExact]
  exact rawDomainTableRep C q g idx.term cmp.term hi hc a ha n hn

#print axioms domainTableRep
end NativeLongAsk.IterativeCollapseTerms

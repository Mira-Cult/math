import OrdinalAnalysisAdaptersOrbitPositionsTyped436.RawBranchSemantics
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

theorem rawBranchEntryRun (g : Nat) (idx cmp bottom domains n tab kt vt ku vu : Term)
    (hk : Silent kt ku) (kv : Value ku) (hv : Silent vt vu) (vv : Value vu) :
    Silent (.app (.app (rawBranchEntry g idx cmp bottom domains n tab) kt) vt)
      (rawBranchBody g idx cmp bottom domains n tab ku vu) := by
  unfold rawBranchEntry
  let lift:=fun (t:Term)=>(t.ren (·+1)).ren (·+1)
  have e:=telescopePending [CN,CN] [kt,vt] [ku,vu]
    (rawBranchBody g (lift idx) (lift cmp) (lift bottom) (lift domains)
      (lift n) (lift tab) (.var 1) (.var 0)) rfl (.cons hk kv (.cons hv vv .nil))
  simp only [lift,apps,lams,rawBranchBodySub,Term.sub,termSubRen,termSubId,env,List.reverse_cons,
    List.reverse_nil,List.nil_append,List.cons_append] at e
  exact e

theorem rawBranchEntryRep {I : Index} (C : CoherentTags I) (q : Nat→Nat→Nat)
    (g : Nat) (idx cmp bottom domains n tab : Term) (a : RawTerm)
    (ha : rawLabels I a) (hn : NumRep (code a) n)
    (hi : IndexDescRep C q g idx) (hc : IndexCmpRep I cmp) (hb : NumRep I.bottom bottom)
    (hdm : DomainTableRep C domains)
    (htab : PartialLookupRep (BranchValue C) (fun i=>rawLabels I (uncode i)) uncode (code a) tab) :
    BranchRep C a (rawBranchEntry g idx cmp bottom domains n tab) := by
  refine ⟨_,.refl _,.lam _ _,?_⟩
  intro k v kt vt hk hv
  obtain ⟨ku,he,kv⟩:=hk
  obtain ⟨vu,ee,vv⟩:=hv
  exact numRepPrefix (rawBranchEntryRun g idx cmp bottom domains n tab kt vt ku vu he kv.1 ee vv.1)
    (rawBranchBodyRep C q g idx cmp bottom domains n tab ku vu a k v ha hn
      ⟨ku,.refl _,kv⟩ ⟨vu,.refl _,vv⟩ hi hc hb hdm htab)

theorem rawBranchStepRun (g : Nat) (idx cmp bottom domains n tab nv tv : Term)
    (hn : Silent n nv) (vn : Value nv) (ht : Silent tab tv) (vt : Value tv) :
    Silent (.app (.app (rawBranchStep g idx cmp bottom domains) n) tab)
      (rawBranchEntry g idx cmp bottom domains nv tv) := by
  unfold rawBranchStep
  let lift:=fun (t:Term)=>(t.ren (·+1)).ren (·+1)
  have e:=telescopePending [CN,BranchTable] [n,tab] [nv,tv]
    (rawBranchEntry g (lift idx) (lift cmp) (lift bottom) (lift domains) (.var 1) (.var 0))
    rfl (.cons hn vn (.cons ht vt .nil))
  simp only [lift,apps,lams,rawBranchEntrySub,Term.sub,termSubRen,termSubId,env,List.reverse_cons,
    List.reverse_nil,List.nil_append,List.cons_append] at e
  exact e

theorem rawBranchStepRep {I : Index} (C : CoherentTags I) (q : Nat→Nat→Nat)
    (g : Nat) (idx cmp bottom domains : Term)
    (hi : IndexDescRep C q g idx) (hc : IndexCmpRep I cmp) (hb : NumRep I.bottom bottom)
    (hdm : DomainTableRep C domains)
    (i : Nat) (n tab : Term) (vi : rawLabels I (uncode i)) (hn : NumRep i n)
    (ht : PartialLookupRep (BranchValue C) (fun j=>rawLabels I (uncode j)) uncode i tab) :
    BranchRep C (uncode i) (.app (.app (rawBranchStep g idx cmp bottom domains) n) tab) := by
  obtain ⟨nv,hnv,vn⟩:=hn
  obtain ⟨tv,htv,vt⟩:=ht.1
  have hn' : NumRep (code (uncode i)) nv := by rw [code_uncode];exact ⟨nv,.refl _,vn⟩
  have ht' : PartialLookupRep (BranchValue C) (fun j=>rawLabels I (uncode j)) uncode (code (uncode i)) tv := by
    rw [code_uncode]
    exact partialLookupAfter htv ht
  exact answerPrefix (rawBranchStepRun g idx cmp bottom domains n tab nv tv hnv vn.1 htv vt)
    (rawBranchEntryRep C q g idx cmp bottom domains nv tv (uncode i) vi hn' hi hc hb hdm ht')

theorem rawBranchTableRun (g : Nat) (idx cmp bottom n v : Term) (h : Silent n v) (hv : Value v) :
    Silent (.app (rawBranchTable g idx cmp bottom) n)
      (rawCourseAt BranchFn rawZeroBranch (rawBranchStep g idx cmp bottom (rawDomainTable g idx cmp)) v) := by
  unfold rawBranchTable
  refine silentTrans (silentAppR h (.lam _ _)) ?_
  have e:=silentBeta CN (rawCourseAt BranchFn rawZeroBranch
      ((rawBranchStep g idx cmp bottom (rawDomainTable g idx cmp)).ren (·+1)) (.var 0)) hv
  unfold Term.plug at e
  simp only [rawCourseAtSub,Term.sub,termSubRen,termSubId,rawZeroBranch,canonicalNumeralSub] at e
  exact e

theorem rawBranchTableRep {I : Index} (C : CoherentTags I) (q : Nat→Nat→Nat)
    (g : Nat) (idx cmp bottom : Term) (hi : IndexDescRep C q g idx) (hc : IndexCmpRep I cmp)
    (hb : NumRep I.bottom bottom)
    (a : RawTerm) (ha : rawLabels I a) (n : Term) (hn : NumRep (code a) n) :
    BranchRep C a (.app (rawBranchTable g idx cmp bottom) n) := by
  obtain ⟨v,hnv,hv⟩:=hn
  apply answerPrefix (rawBranchTableRun g idx cmp bottom n v hnv hv.1)
  have hdm:DomainTableRep C (rawDomainTable g idx cmp):=rawDomainTableRep C q g idx cmp hi hc
  have h:=rawCourseAtAdmissibleRep (R:=BranchValue C) (valid:=fun i=>rawLabels I (uncode i))
    (f:=uncode) BranchFn rawZeroBranch (rawBranchStep g idx cmp bottom (rawDomainTable g idx cmp)) v (code a)
    ⟨v,.refl _,hv⟩ (by simpa [uncode_code] using ha)
    (rawBranchStepRep C q g idx cmp bottom (rawDomainTable g idx cmp) hi hc hb hdm)
  simpa [uncode_code,BranchRep] using h

theorem branchTableRep {I : Index} (C : CoherentTags I) (q : Nat→Nat→Nat)
    (idx : Tm g Δ Γ IndexFn) (cmp : Tm g Δ Γ CTy) (bottom : Tm g Δ Γ CN)
    (hi : IndexDescRep C q g idx.term) (hc : IndexCmpRep I cmp.term) (hb : NumRep I.bottom bottom.term)
    (a : RawTerm) (ha : rawLabels I a) (n : Term) (hn : NumRep (code a) n) :
    BranchRep C a (.app (branchTable idx cmp bottom).term n) := by
  rw [rawBranchTableExact]
  exact rawBranchTableRep C q g idx.term cmp.term bottom.term hi hc hb a ha n hn

#print axioms branchTableRep
end NativeLongAsk.IterativeCollapseTerms

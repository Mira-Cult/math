import LaverNativeNestedEigenRun
namespace LaverNestedTheoryKernel
open Z3Source RichGentzen RichGentzen.Internal RichGentzen.Signed
open NativeLazyReceipt.Semantic NativeLazyReceipt.Semantic.Polynomial LaverNativeMarkedMixNativeBridge
set_option maxHeartbeats 1000000
set_option linter.unusedSimpArgs false

def NestedEigenRun.firstQuote {z} (R : NestedEigenRun z) : Nat :=
  patchQuote z.tree R.inner.o.target R.inner.replacement

def NestedEigenRun.secondQuote {z} (R : NestedEigenRun z) : Nat :=
  patchQuote R.mid R.outer.o.target R.outer.replacement

def NestedEigenRun.firstPrice {z} (R : NestedEigenRun z) : Nat := R.inner.commands+R.firstQuote

def NestedEigenRun.secondPrice {z} (R : NestedEigenRun z) : Nat := R.outer.commands+R.secondQuote

def NestedEigenRun.staleTicket {z} (R : NestedEigenRun z) : TheoryTicket :=
  {R.outer.ticket 1 with old:=R.before.current}

theorem NestedEigenRun.firstEdit {z} (R : NestedEigenRun z) :
    theoryEdit nestedEigenSource 2 nestedEigenFrame ⟨z.tree,0,R.firstQuote⟩ (R.inner.ticket 0)=some ⟨R.mid,1,0⟩ := by
  have hq := patchQuote_exact R.inner.targetOK R.firstPatch
  have hf : cutRecords R.mid+1≤R.firstQuote := by exact Nat.le_of_eq hq.symm
  have h := theoryEdit_complete (st:=⟨z.tree,0,R.firstQuote⟩) (t:=R.inner.ticket 0)
    rfl R.inner.sourceOK R.inner.targetOK R.inner.frameOK R.inner.localOK R.firstPatch hf
  change theoryEdit _ _ _ _ _=some ⟨R.mid,1,R.firstQuote-(cutRecords R.mid+1)⟩ at h
  rw [show R.firstQuote=cutRecords R.mid+1 from hq,Nat.sub_self] at h
  -- Keep the input quote in its original spelling.
  simpa only [nestedEigenCtx,List.length_cons,List.length_nil,Nat.zero_add,show R.firstQuote=cutRecords R.mid+1 from hq] using h

theorem NestedEigenRun.secondEdit {z} (R : NestedEigenRun z) :
    theoryEdit nestedEigenSource 2 nestedEigenFrame ⟨R.mid,1,R.secondQuote⟩ (R.outer.ticket 1)=some ⟨R.out,2,0⟩ := by
  have hq : R.secondQuote=cutRecords R.out+1 := patchQuote_exact R.outer.targetOK R.secondPatch
  have hf : cutRecords R.out+1≤R.secondQuote := Nat.le_of_eq hq.symm
  have h := theoryEdit_complete (st:=⟨R.mid,1,R.secondQuote⟩) (t:=R.outer.ticket 1)
    rfl R.outer.sourceOK R.outer.targetOK R.outer.frameOK R.outer.localOK R.secondPatch hf
  change theoryEdit _ _ _ _ _=some ⟨R.out,2,R.secondQuote-(cutRecords R.out+1)⟩ at h
  simpa only [nestedEigenCtx,List.length_cons,List.length_nil,Nat.zero_add,hq,Nat.sub_self] using h

theorem NestedEigenRun.rejectStale {z} (R : NestedEigenRun z) (credit : Nat) :
    theoryEdit nestedEigenSource 2 nestedEigenFrame ⟨R.mid,1,credit⟩ R.staleTicket=none := by
  have hget : getCut R.mid R.outer.o.targetPath=some R.after.current := by
    rw [R.outerView]; exact R.after.targetOK
  have hc : getCut R.mid R.outer.o.targetPath≠some R.before.current := by
    rw [hget]; intro h; exact R.changed (Option.some.inj h)
  unfold NestedEigenRun.staleTicket theoryEdit RawSymbolicSite.ticket
  simp [hc]

/-- Two distinct preowned native omega slots. After first actual edit,
   only the second current-subtree command price and record quote are
   issued. Stale original target ticket is rejected at the same epoch.
   Native debit counts representative command and root record replay,
   not CPU cost of preparing the checked local job certificates. -/
theorem nestedEigenPaid {z} (R : NestedEigenRun z) :
    ∃ rank root firstGrant middle secondGrant done,
      RankSpec (topScale ordScale) execEpsilonDesc.sem rank ∧
      rank root=some (clockOrd 2 0) ∧
      Step execEpsilonDesc.sem firstGrant root ∧
      rank firstGrant=some (clockOrd 1 R.firstPrice) ∧
      NativeUnitBlock rank 1 R.firstPrice firstGrant 0 middle ∧
      theoryEdit nestedEigenSource 2 nestedEigenFrame ⟨z.tree,0,R.firstQuote⟩ (R.inner.ticket 0)=some ⟨R.mid,1,0⟩ ∧
      rank middle=some (clockOrd 1 0) ∧
      theoryEdit nestedEigenSource 2 nestedEigenFrame ⟨R.mid,1,R.secondQuote⟩ R.staleTicket=none ∧
      Step execEpsilonDesc.sem secondGrant middle ∧
      rank secondGrant=some (clockOrd 0 R.secondPrice) ∧
      NativeUnitBlock rank 0 R.secondPrice secondGrant 0 done ∧
      theoryEdit nestedEigenSource 2 nestedEigenFrame ⟨R.mid,1,R.secondQuote⟩ (R.outer.ticket 1)=some ⟨R.out,2,0⟩ ∧
      rank done=some (clockOrd 0 0) ∧ R.out.check 2 nestedEigenFrame=true ∧ targetCuts R.out=0 := by
  obtain ⟨_,rank,RS,_,attained⟩ := execEpsilon_certificate
  obtain ⟨root,_,hr⟩ := attained (clockOrd 2 0)
  have hl : (topScale ordScale).lt (some (clockOrd 1 R.firstPrice)) (rank root) := by rw [hr.2]; exact clockOrd_grant 1 _
  obtain ⟨g,hg,hgr⟩ := RS.allLower root _ hl
  obtain ⟨middle,hb,hm⟩ := nativeUnitBlock RS 1 R.firstPrice R.firstPrice (Nat.le_refl _) g hgr
  rw [Nat.sub_self] at hb hm
  have hl' : (topScale ordScale).lt (some (clockOrd 0 R.secondPrice)) (rank middle) := by rw [hm]; exact clockOrd_grant 0 _
  obtain ⟨g',hg',hgr'⟩ := RS.allLower middle _ hl'
  obtain ⟨done,hb',hd⟩ := nativeUnitBlock RS 0 R.secondPrice R.secondPrice (Nat.le_refl _) g' hgr'
  rw [Nat.sub_self] at hb' hd
  exact ⟨rank,root,g,middle,g',done,RS,hr.2,hg,hgr,hb,R.firstEdit,hm,R.rejectStale _,hg',hgr',hb',R.secondEdit,hd,R.outChecked,R.outCF⟩

#print axioms nestedEigenPaid
end LaverNestedTheoryKernel

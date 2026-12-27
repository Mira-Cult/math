import LaverNativeLivePostorderProof
namespace LaverNestedTheoryKernel
open Z3Source RichGentzen RichGentzen.Internal RichGentzen.Signed
open LaverNativeFixedInduction
open NativeLazyReceipt.Semantic NativeLazyReceipt.Semantic.Polynomial LaverNativeMarkedMixNativeBridge
set_option maxHeartbeats 1000000
set_option linter.unusedSimpArgs false

def eigenSourceB : Pf→Bool
  | .allR _ _ _ _ | .exL _ _ _ _=>true
  | _=>false

theorem eigenSourceB_exact (p : Pf) : eigenSourceB p=true ↔ EigenSource p := by cases p <;> simp [eigenSourceB,EigenSource]

/-- Check and initialize original selected live owner; no symbolic proof
   is compiled for an ancestor before its descendant has been edited. -/
def initLiveEigen {c p C z} (o : ActualOrigin z) : Option (LiveEigenSite c p C z z.tree) := do
  if he : eigenSourceB o.val.source=true then
    if hs : getSource p o.val.sourcePath=some o.val.source then
      if ht : getCut z.tree o.val.targetPath=some o.val.target then
        if hf : frameAt C z.tree o.val.targetPath=some o.val.frame then
          if hx : sameEigenShellB o.val.target o.val.target=true then
            pure ⟨o.val,o.val.target,o.property,(eigenSourceB_exact _).mp he,hs,ht,hf,(sameEigenShellB_exact _ _).mp hx⟩
          else none
        else none
      else none
    else none
  else none

theorem initLiveEigen_some {c p q z} (h : compileRawRoot c p=some z) (hq : infer c p=some q)
    (o : ActualOrigin z) (he : EigenSource o.val.source) :
    ∃ S, initLiveEigen (c:=c) (p:=p) (C:=translate c q) o=some S ∧ S.owner=o.val := by
  obtain ⟨v,hv,_,_,ha,_⟩ := compileRawRoot_checked h
  rw [hq] at hv; cases hv
  have ha' := List.all_eq_true.mp ha _ o.property
  simp only [originOK,Bool.and_eq_true,decide_eq_true_eq] at ha'
  obtain ⟨⟨⟨⟨hs,ht⟩,hf⟩,_⟩,_⟩ := ha'
  have he' := (eigenSourceB_exact _).mpr he
  have H := eigenOriginalShell he (rawRoot_allR h o.val o.property) (rawRoot_exL h o.val o.property)
  have hx := (sameEigenShellB_exact _ _).mpr H
  simp [initLiveEigen,he',hs,ht,hf,hx]

def initLiveBank {c p C z} (os : List (ActualOrigin z)) : Option (List (LiveEigenSite c p C z z.tree)) :=
  os.mapM (initLiveEigen (c:=c) (p:=p) (C:=C))

theorem initLiveBank_some {c p q z} (h : compileRawRoot c p=some z) (hq : infer c p=some q)
    (os : List (ActualOrigin z)) (he : ∀ o∈os, EigenSource o.val.source) :
    ∃ xs, initLiveBank (c:=c) (p:=p) (C:=translate c q) os=some xs ∧ xs.map LiveEigenSite.owner=os.map Subtype.val := by
  induction os with
  | nil=>exact ⟨[],rfl,rfl⟩
  | cons o os ih=>
    obtain ⟨S,hS,ho⟩ := initLiveEigen_some h hq o (he o List.mem_cons_self)
    obtain ⟨xs,hxs,hm⟩ := ih (fun a ha=>he a (List.mem_cons_of_mem _ ha))
    unfold initLiveBank at hxs ⊢
    exact ⟨S::xs,by simp [List.mapM_cons,hS,hxs,Bind.bind,Option.bind],by simp [ho,hm]⟩

/-- End-to-end finite explicitly selected postorder: exact original raw
   source is compiled once; all current target closures are built from
   live site bank after earlier edits. Input ordering is an explicit
   finite source antichain/nesting condition (not unrestricted schedule). -/
theorem originalLivePostorder {c p q z} (hk : 1<c.length) (h : compileRawRoot c p=some z) (hq : infer c p=some q)
    (os : List (ActualOrigin z)) (he : ∀ o∈os, EigenSource o.val.source)
    (ho : os.Pairwise (fun a b=>FutureOwner a.val b.val)) :
    ∃ xs, initLiveBank (c:=c) (p:=p) (C:=translate c q) os=some xs ∧ xs.map LiveEigenSite.owner=os.map Subtype.val ∧
      ∃ rank actor done receipts out,
        RankSpec (topScale ordScale) execEpsilonDesc.sem rank ∧ rank actor=some (clockOrd os.length 0) ∧
        runLivePostorder os.length z.tree xs 0=some (receipts,out) ∧
        receipts.map LivePostorderReceipt.owner=os.map Subtype.val ∧ out.check c.length (translate c q)=true ∧
        LivePostorderHistory rank c p (translate c q) z z.tree xs 0 actor receipts out done ∧ rank done=some (clockOrd 0 0) := by
  obtain ⟨xs,hxs,hm⟩ := initLiveBank_some h hq os he
  have H : (xs.map LiveEigenSite.owner).Pairwise FutureOwner := by rw [hm,List.pairwise_map]; exact ho
  rw [List.pairwise_map] at H
  obtain ⟨v,hv,hcheck,_,_,_⟩ := compileRawRoot_checked h
  rw [hq] at hv; cases hv
  obtain ⟨rank,actor,done,receipts,out,RS,ha,hr,hOwn,hout,hist,hd⟩ := finiteLivePostorder
    (rootOriginAncestry h) (rootOriginSeparate h) (rawRoot_allR h) (rawRoot_exL h) (translate_typed hk hq) xs H hcheck
  have hlen : xs.length=os.length := by simpa using congrArg List.length hm
  rw [hlen] at ha hr
  exact ⟨xs,hxs,hm,rank,actor,done,receipts,out,RS,ha,hr,hOwn.trans hm,hout,hist,hd⟩

#print axioms originalLivePostorder
end LaverNestedTheoryKernel

import FiniteOrderCollapsing.PRA.LazyPRASemanticCall
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1000000
namespace FiniteTrace.LazyNumeric
open Aperture.Bridge Aperture.Code Aperture.PRA Aperture.PRA.Packed Aperture.PRA.Packed.Rows
attribute [local instance] Classical.propDecidable
noncomputable section
variable {M : Type} [Ops M] [Model M]

theorem subLeLeftM (a b : M) : a⊖ₚ b≤ₚ a := by
  refine Model.induction (fun i => a⊖ₚ i≤ₚ a) (by pra_matrix) ?_ ?_ b
  · rw [subZ];exact leR _
  · intro i ih;rw [subS]
    by_cases hz : a⊖ₚ i=Z
    · rw [hz,predZ];exact leZ _
    · have h : P (a⊖ₚ i)≤ₚ a⊖ₚ i := by
        conv => rhs;rw [←pos hz]
        exact leStep _
      exact leTrans h ih

theorem iterOddArithmetic (n j : M) (h : j<ₚ n) :
    let rem := n⊖ₚ j
    let i := (rem⊕ₚ rem)⊖ₚ O
    i<ₚ S (S (n⊕ₚ n)) ∧ i≠S (n⊕ₚ n) ∧ modTwoM i≠Z ∧ n⊖ₚ halfM (S i)=j := by
  dsimp only
  let rem := n⊖ₚ j
  let q := n⊖ₚ S j
  have hr : rem=S q := ltDiff h
  have hi : (rem⊕ₚ rem)⊖ₚ O=S (q⊕ₚ q) := by rw [hr,addS,addSucc,O,subSS,subZ]
  change ((rem⊕ₚ rem)⊖ₚ O)<ₚ _ ∧ _≠_ ∧ modTwoM ((rem⊕ₚ rem)⊖ₚ O)≠Z ∧ _=_
  rw [hi]
  have hd : S (S (q⊕ₚ q))≤ₚ n⊕ₚ n := by
    have h0 : rem≤ₚ n := subLeLeftM _ _
    have h1 := leTrans (leAddRight h0 rem) (leAddLeft n h0)
    rw [hr,addS,addSucc] at h1;exact h1
  refine ⟨leTrans hd (leTrans (leStep _) (leStep _)),ltNe (leTrans hd (leStep _)),?_,?_⟩
  · unfold modTwoM
    rw [(halfEvenOddM q).2]
    have he : S (q⊕ₚ q)⊖ₚ (q⊕ₚ q)=O := by rw [show S (q⊕ₚ q)=O⊕ₚ(q⊕ₚ q) from by rw [O,addSucc,addZero],cancelRight]
    rw [he];exact Equations.nz _
  · have he : S (S (q⊕ₚ q))=S q⊕ₚ S q := by rw [addS,addSucc]
    rw [he,(halfEvenOddM (S q)).1,←hr]
    have hinv := invSub j n (leTrans (leStep _) h)
    change j⊕ₚ rem=n at hinv
    exact (congrArg (fun w => w⊖ₚ rem) hinv.symm).trans (cancelRight _ _)

theorem iterOddChildM (n j f x : M) (h : j<ₚ n) :
    iteratorChildM n f x (((n⊖ₚ j)⊕ₚ(n⊖ₚ j))⊖ₚ O)=callCostM (nodeM 0 [f]) (nodeM 4 [j,f,nodeM 0 [x]]) := by
  obtain ⟨h1,h2,h3,h4⟩ := iterOddArithmetic n j h
  unfold iteratorChildM
  simp only [h1,h2,h3,h4,ite_true,ite_false]
theorem callIterChildM (n f x i : M) :
    callChildM (nodeM 2 [n,f]) x i=iteratorChildM n f x i := by
  rw [callChildE]
  simp only [fieldNodeListM,List.getElem?_cons_zero,List.getElem?_cons_succ,Option.getD_some,
    selectM,litEqIff,show 2≠0 by decide,show 2≠1 by decide,ite_false,ite_true,eq_self]

theorem semRetStepM (m n a k : M) (hg : geoKM k=O) (h : semRetStateM m a k) :
    semStepOK m (shadowStepM n (retStateM a k)) := by
  rw [retStepM]
  obtain ⟨hk,ha⟩ := h
  cases geoKInv k hg with
  | done =>
    unfold retOutM
    simp only [fieldNodeListM,List.getElem?_cons_zero,Option.getD_some,selectM,eq_self,ite_true]
    exact Or.inl rfl
  | arg x env p post k _ _ =>
    let oldK := nodeM 1 [x,env,p,post,k]
    have hd : semExpectedM oldK m=S (P (semExpectedM oldK m)) := (pos hk).symm
    obtain ⟨hc,he⟩ := (semKArgM _ _ _ _ _ _ _).mp hd
    obtain ⟨hko,hp,hback,hx,henv,hv,hex,hwidth⟩ := hc
    rw [show P (semExpectedM oldK m)=nodeM 1 [appLeftM m p,appEnvM m p] from he] at ha
    have hnewcert : fnCertM m a p post k := ⟨hko,hp,hback,ha⟩
    let newK := nodeM 2 [a,p,post,k]
    have hnew : semExpectedM newK m=S (nodeM 1 [x,majorM env]) :=
      (semKFnM _ _ _ _ _ _).mpr ⟨hnewcert,by rw [hx,henv]⟩
    have hp' := appPathChildM hp (lit 2)
    rw [appChildTwoM,hx,henv] at hp'
    unfold retOutM
    simp only [fieldNodeListM,List.getElem?_cons_zero,List.getElem?_cons_succ,Option.getD_some,selectM,litEqIff,Nat.one_ne_zero,eq_self,ite_true,ite_false]
    apply semStepEval
    refine ⟨hp',hv,hex,?_,by rw [hnew];exact Equations.nz _,by rw [hnew,predS,backChainNil]⟩
    rw [←henv];exact hwidth
  | fn f p post k _ _ =>
    let oldK := nodeM 2 [f,p,post,k]
    have hd : semExpectedM oldK m=S (P (semExpectedM oldK m)) := (pos hk).symm
    obtain ⟨hc,he⟩ := (semKFnM _ _ _ _ _ _).mp hd
    obtain ⟨hko,hp,hback,hf⟩ := hc
    rw [show P (semExpectedM oldK m)=nodeM 1 [appRightM m p,appEnvM m p] from he] at ha
    have hp' := appPathChildM hp Z
    rw [appChildZeroM] at hp'
    have hpath : callPathM (rootCostM m) (prefixSlotM p Z zeroReceiptM) (nodeM 0 [fieldM 2 f,fieldM 2 a]) (majorM (fieldM 1 f)) (majorM (fieldM 1 a)) := by
      apply callPathBuild hp'
      · simpa only [fieldNodeListM,List.getElem?_cons_zero,List.getElem?_cons_succ,Option.getD_some] using hf.2
      · simpa only [fieldNodeListM,List.getElem?_cons_zero,List.getElem?_cons_succ,Option.getD_some] using ha.2
    have hback' := backChainPushM hback (backAppLinkM hf.2 ha.2)
    unfold retOutM
    simp only [fieldNodeListM,List.getElem?_cons_zero,List.getElem?_cons_succ,Option.getD_some,selectM,litEqIff,show 2≠0 by decide,show 2≠1 by decide,eq_self,ite_true,ite_false]
    apply semStepCall
    exact ⟨hpath,hf.1,ha.1,hko,hback'⟩
  | more total j f p r post k _ _ _ =>
    let oldK := nodeM 3 [total,j,f,p,r,post,k]
    have hd : semExpectedM oldK m=S (P (semExpectedM oldK m)) := (pos hk).symm
    obtain ⟨hc,he⟩ := (semKMoreM _ _ _ _ _ _ _ _ _).mp hd
    obtain ⟨hko,hp,hx0,hf,hj,hback⟩ := hc
    let x0 := P (moreX0M m p r)
    rw [show P (semExpectedM oldK m)=nodeM 4 [j,majorM f,nodeM 0 [x0]] from he] at ha
    unfold retOutM
    simp only [fieldNodeListM,List.getElem?_cons_zero,List.getElem?_cons_succ,Option.getD_some,selectM,litEqIff,show 3≠0 by decide,show 3≠1 by decide,show 3≠2 by decide,eq_self,ite_true,ite_false]
    split
    · rename_i hlt
      let i := ((total⊖ₚ j)⊕ₚ(total⊖ₚ j))⊖ₚ O
      have hp' := callPathChild hp i
      rw [callIterChildM,iterOddChildM _ _ _ _ hlt] at hp'
      have hpath : callPathM (rootCostM m) (prefixSlotM p i r) (nodeM 0 [Z,fieldM 2 a]) (majorM f) (majorM (fieldM 1 a)) := by
        apply callPathBuild hp'
        · simp only [fieldNodeListM,List.getElem?_cons_zero,List.getElem?_cons_succ,Option.getD_some,headReceiptM]
        · simpa only [fieldNodeListM,List.getElem?_cons_zero,List.getElem?_cons_succ,Option.getD_some] using ha.2
      let newK := nodeM 3 [total,S j,f,p,r,post,k]
      have hnewcert := moreCertBuild hko hp hf hlt hback
      have hnew : semExpectedM newK m=S (nodeM 4 [S j,majorM f,nodeM 0 [x0]]) :=
        (semKMoreM _ _ _ _ _ _ _ _ _).mpr ⟨hnewcert,rfl⟩
      apply semStepCall
      refine ⟨hpath,hf,ha.1,by rw [hnew];exact Equations.nz _,?_⟩
      rw [hnew,predS]
      exact backChainPushM (backChainNil _) (backAccumLinkM ha.2)
    · rename_i hlt
      have heq : j=total := (ltOrEq hj).resolve_left hlt
      have hback' := backChainPushM hback (backIteratorLinkM total (majorM f) x0)
      rw [heq] at ha
      exact semStepRet (semRetFromFinish hko hback' ha)

#print axioms iterOddChildM
#print axioms semRetStepM
end
end FiniteTrace.LazyNumeric


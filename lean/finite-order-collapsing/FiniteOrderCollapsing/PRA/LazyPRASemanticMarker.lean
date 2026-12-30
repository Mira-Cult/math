import FiniteOrderCollapsing.PRA.LazyPRASemanticReturn
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1000000
namespace FiniteTrace.LazyNumeric
open Aperture.Bridge Aperture.Code Aperture.PRA Aperture.PRA.Packed Aperture.PRA.Packed.Rows
attribute [local instance] Classical.propDecidable
noncomputable section
variable {M : Type} [Ops M] [Model M]

theorem literalEvalM (e env p post l : M) :
    literalMarkM (evalStateM e env p post l)=posM (evalMarkPrefixM e p) zeroReceiptM := by
  rw [literalMarkE]
  simp only [evalStateM,fieldNodeListM,List.getElem?_cons_zero,List.getElem?_cons_succ,Option.getD_some,litEqIff,show 0≠2 by decide,ite_false]
  unfold at1 markerPR
  simp only [dispatchAllE,fieldE',Equations.proj,push,Fin.cases_zero,fieldNodeListM,List.getElem?_cons_zero,Option.getD_some,selectM,eq_self,ite_true,List.map_cons,List.map_nil]
  unfold markerEvalPR evalMarkPrefixM
  rw [posE,eqIfE',numPRE,slotAtE]
  simp only [fieldE',Equations.proj,push,Fin.cases_zero,fieldNodeListM,List.getElem?_cons_zero,List.getElem?_cons_succ,Option.getD_some,zeroReceiptE]

theorem literalCallM (f x p r post l : M) :
    literalMarkM (callStateM f x p r post l)=
      let o := openM f x r
      let w := fieldM 1 o
      let r' := fieldM 3 o
      let p' := appendM p (fieldM 4 o)
      let n := fieldM 1 w
      selectM (fieldM 0 w) 0 [posM p' r',posM (prefixSlotM p' (lit 1) r') zeroReceiptM,
          posM (prefixSlotM p' (S (n⊕ₚ n)) r') zeroReceiptM] := by
  rw [literalMarkE]
  simp only [callStateM,fieldNodeListM,List.getElem?_cons_zero,List.getElem?_cons_succ,Option.getD_some,litEqIff,show 1≠2 by decide,ite_false]
  unfold at1 markerPR
  simp only [dispatchAllE,fieldE',Equations.proj,push,Fin.cases_zero,fieldNodeListM,List.getElem?_cons_zero,Option.getD_some,selectM,litEqIff,Nat.one_ne_zero,ite_false,ite_true,eq_self,List.map_cons,List.map_nil]
  unfold markerCallPR
  simp only [dispatchAllE,posE,slotE,numPRE,zeroReceiptE,fieldE',Equations.proj,push,Fin.cases_zero,fieldNodeListM,List.getElem?_cons_zero,List.getElem?_cons_succ,Option.getD_some,List.map_cons,List.map_nil,twoE,threeE,oneE,incE,addE]
  rfl

theorem literalRetM (a l : M) : literalMarkM (retStateM a l)=posM (boundaryM l) zeroReceiptM := by
  rw [literalMarkE]
  simp only [retStateM,fieldNodeListM,List.getElem?_cons_zero,List.getElem?_cons_succ,Option.getD_some,eq_self,ite_true]
  split
  · rename_i h
    rw [boundaryEqM,h]
    simp only [selectM,eq_self,ite_true]
  · unfold at1 markerPR
    simp only [dispatchAllE,fieldE',Equations.proj,push,Fin.cases_zero,fieldNodeListM,List.getElem?_cons_zero,Option.getD_some,selectM,litEqIff,show 2≠0 by decide,show 2≠1 by decide,ite_false,ite_true,eq_self,List.map_cons,List.map_nil]
    unfold markerRetPR
    rw [posE,boundaryEqM]
    simp only [dispatchAllE,slotAtE,slotE,numPRE,zeroReceiptE,fieldE',Equations.zero,Equations.proj,push,Fin.cases_zero,fieldNodeListM,List.getElem?_cons_zero,List.getElem?_cons_succ,Option.getD_some,List.map_cons,List.map_nil,subE,addE]

theorem oneLeafM : leafM (nodeM 0 [] : M) zeroReceiptM=O := by
  rw [leafE]
  simp only [zeroReceiptM,fieldNodeListM,List.getElem?_cons_zero,List.getElem?_cons_succ,Option.getD_some,
    selectM,eq_self,ite_true,addZ]
theorem onePathLegal {root p : M} (h : pathCostM root p=oneCostM) : checkM root p zeroReceiptM=O :=
  checkAcceptM h oneLeafM
theorem evalLeafM {root p e ev : M} (h : pathCostM root p=evalCostM e ev) (he : fieldM 0 e≠lit 2) :
    checkM root p zeroReceiptM=O := by
  apply checkAcceptM h
  rw [leafE]
  simp only [zeroReceiptM,fieldNodeListM,List.getElem?_cons_zero,List.getElem?_cons_succ,Option.getD_some,
    selectM,litEqIff,show 2≠0 by decide,show 2≠1 by decide,eq_self,ite_true,ite_false,addZ,he]

theorem appLeafChildM (f x ev i : M) (hi : i=lit 1 ∨ i=lit 3 ∨ i=lit 5) :
    appChildM (nodeM 2 [f,x]) ev i=oneCostM := by
  rw [appChildE]
  rcases hi with h|h|h <;> rw [h] <;>
    simp only [fieldNodeListM,List.getElem?_cons_zero,List.getElem?_cons_succ,Option.getD_some,selectM,litEqIff,
      show 1≠0 by decide,show 3≠0 by decide,show 3≠1 by decide,show 3≠2 by decide,show 5≠0 by decide,show 5≠1 by decide,
      show 5≠2 by decide,show 5≠3 by decide,show 5≠4 by decide,eq_self,ite_true,ite_false]

theorem appSlotLegalM {m p f x ev i : M} (hp : pathCostM (rootCostM m) p=evalCostM (nodeM 2 [f,x]) ev)
    (hi : i=lit 1 ∨ i=lit 3 ∨ i=lit 5) : checkM (rootCostM m) (prefixSlotM p i zeroReceiptM) zeroReceiptM=O := by
  apply onePathLegal
  rw [appPathChildM hp,appLeafChildM _ _ _ _ hi]

theorem rootChildZeroM (m : M) : pathCostM (rootCostM m) (prefixSlotM Z Z zeroReceiptM)=oneCostM := by
  unfold pathCostM
  rw [followSlotM,followNilM,predS,ite_eq_right (Equations.nz _),nextE]
  simp only [rootCostM,zeroReceiptM,fieldNodeListM,List.getElem?_cons_zero,List.getElem?_cons_succ,Option.getD_some,
    selectM,litEqIff,Nat.one_ne_zero,eq_self,ite_true,ite_false,addZ,show (Z:M)=lit 0 from rfl]
  rw [show (lit 0:M)=Z from rfl,addZ,eq_self,ite_true]

theorem rootChildOneM (m : M) : pathCostM (rootCostM m) (prefixSlotM Z (lit 1) zeroReceiptM)=evalCostM m Z := by
  unfold pathCostM
  rw [followSlotM,followNilM,predS,ite_eq_right (Equations.nz _),nextE]
  simp only [rootCostM,zeroReceiptM,fieldNodeListM,List.getElem?_cons_zero,List.getElem?_cons_succ,Option.getD_some,
    selectM,litEqIff,Nat.one_ne_zero,eq_self,ite_true,ite_false,addZ]

theorem callClosureLeafM {root p r b env x : M} (hp : callPathM root p r (nodeM 0 [b,env]) x) :
    checkM root (prefixSlotM p (lit 1) r) zeroReceiptM=O := by
  apply onePathLegal
  rw [callPathChild hp,callChildE]
  simp only [fieldNodeListM,List.getElem?_cons_zero,List.getElem?_cons_succ,Option.getD_some,
    selectM,litEqIff,Nat.one_ne_zero,eq_self,ite_true,ite_false]

theorem callIterEndLeafM {root p r n f x : M} (hp : callPathM root p r (nodeM 2 [n,f]) x) :
    checkM root (prefixSlotM p (S (n⊕ₚ n)) r) zeroReceiptM=O := by
  apply onePathLegal
  rw [callPathChild hp,callIterChildM,iteratorChildM]
  simp only [show S (n⊕ₚ n)<ₚ S (S (n⊕ₚ n)) from leR _,eq_self,ite_true]

theorem callIterEvenLeafM {root p r n f x rem : M} (hp : callPathM root p r (nodeM 2 [n,f]) x)
    (hr : rem≤ₚ n) : checkM root (prefixSlotM p (rem⊕ₚ rem) r) zeroReceiptM=O := by
  apply onePathLegal
  rw [callPathChild hp,callIterChildM,iteratorChildM]
  have hh : rem⊕ₚ rem≤ₚ n⊕ₚ n := leTrans (leAddRight hr rem) (leAddLeft n hr)
  have hlt : (rem⊕ₚ rem)<ₚ S (n⊕ₚ n) := leSucc hh
  have hlt' : (rem⊕ₚ rem)<ₚ S (S (n⊕ₚ n)) := leTrans hlt (leStep _)
  have he : modTwoM (rem⊕ₚ rem)=Z := by unfold modTwoM;rw [(halfEvenOddM rem).1,subSelf]
  simp only [hlt',ite_true,ltNe hlt,ite_false,he,eq_self]

def legalMarkM (m s : M) := at2 markerLegalPR m (literalMarkM s)

theorem evalLegalM (m e env p post k : M) (h : semEvalStateM m e env p post k) :
    legalMarkM m (evalStateM e env p post k)=O := by
  obtain ⟨hp,_,he,_,_,_⟩ := h
  unfold legalMarkM
  rw [literalEvalM,markerLegalE,evalMarkPrefixM]
  cases exprInvM e he with
  | var i =>
    simp only [fieldNodeListM,List.getElem?_cons_zero,Option.getD_some,litEqIff,show 0≠2 by decide,ite_false]
    exact evalLeafM hp (by rw [fieldNodeListM];change (lit 0:M)≠lit 2;intro e;exact (by decide : 0≠2) ((litEqIff 0 2).mp e))
  | lam b hb =>
    simp only [fieldNodeListM,List.getElem?_cons_zero,Option.getD_some,litEqIff,show 1≠2 by decide,ite_false]
    exact evalLeafM hp (by rw [fieldNodeListM];change (lit 1:M)≠lit 2;intro e;exact (by decide : 1≠2) ((litEqIff 1 2).mp e))
  | draw =>
    simp only [fieldNodeListM,List.getElem?_cons_zero,Option.getD_some,litEqIff,show 3≠2 by decide,ite_false]
    exact evalLeafM hp (by rw [fieldNodeListM];change (lit 3:M)≠lit 2;intro e;exact (by decide : 3≠2) ((litEqIff 3 2).mp e))
  | app f x hf hx =>
    simp only [fieldNodeListM,List.getElem?_cons_zero,Option.getD_some,eq_self,ite_true]
    exact appSlotLegalM hp (Or.inr (Or.inr rfl))

theorem callLegalM (m f x p r post k : M) (hfShape : shapeW f) (h : semCallStateM m f x p r post k) :
    legalMarkM m (callStateM f x p r post k)=O := by
  obtain ⟨hp,hf,_,_,_⟩ := h
  have hopen := semOpenRun hf hp
  have hshape := shapeOpenM f x r hfShape
  unfold legalMarkM
  rw [literalCallM]
  let o := openM f x r
  let w := fieldM 1 o
  let r' := fieldM 3 o
  let p' := appendM p (fieldM 4 o)
  obtain ⟨_,_,hw,hp',_⟩ := hopen
  change semW w at hw
  change callPathM (rootCostM m) p' r' (majorM w) (majorM x) at hp'
  have htag : fieldM 0 w=lit 0 ∨ fieldM 0 w=lit 1 ∨ fieldM 0 w=lit 2 := hshape.2
  change at2 markerLegalPR m (selectM (fieldM 0 w) 0 [posM p' r',posM (prefixSlotM p' (lit 1) r') zeroReceiptM,
    posM (prefixSlotM p' (S (fieldM 1 w⊕ₚ fieldM 1 w)) r') zeroReceiptM])=O
  generalize hw' : w=w' at hw hp' htag ⊢
  cases semWInv w' hw with
  | num a =>
    simp only [fieldNodeListM,List.getElem?_cons_zero,List.getElem?_cons_succ,Option.getD_some,selectM,eq_self,ite_true,markerLegalE]
    rw [majorNode0] at hp'
    exact callLeafM hp' (by simp only [fieldNodeListM,List.getElem?_cons_zero,Option.getD_some])
  | clos b env he hc =>
    simp only [fieldNodeListM,List.getElem?_cons_zero,List.getElem?_cons_succ,Option.getD_some,selectM,litEqIff,Nat.one_ne_zero,eq_self,ite_true,ite_false,markerLegalE]
    rw [majorNode1] at hp'
    exact callClosureLeafM hp'
  | iter n child hf =>
    simp only [fieldNodeListM,List.getElem?_cons_zero,List.getElem?_cons_succ,Option.getD_some,selectM,litEqIff,show 2≠0 by decide,show 2≠1 by decide,eq_self,ite_true,ite_false,markerLegalE]
    rw [majorNode2] at hp'
    exact callIterEndLeafM hp'
  | join h i n child hf hc =>
    simp only [fieldNodeListM,List.getElem?_cons_zero,Option.getD_some,litEqIff,show 3≠0 by decide,show 3≠1 by decide,show 3≠2 by decide,false_or] at htag

theorem retLegalM (m a k : M) (hg : geoKM k=O) (h : semRetStateM m a k) :
    legalMarkM m (retStateM a k)=O := by
  obtain ⟨hk,_⟩ := h
  unfold legalMarkM
  rw [literalRetM,markerLegalE]
  cases geoKInv k hg with
  | done =>
    rw [boundaryDone]
    exact onePathLegal (rootChildZeroM m)
  | arg x env p post k _ _ =>
    have hd := (pos hk).symm
    obtain ⟨hc,_⟩ := (semKArgM m x env p post k _).mp hd
    rw [boundaryArg]
    exact appSlotLegalM hc.2.1 (Or.inr (Or.inl rfl))
  | fn f p post k _ _ =>
    have hd := (pos hk).symm
    obtain ⟨hc,_⟩ := (semKFnM m f p post k _).mp hd
    rw [boundaryFn]
    exact appSlotLegalM hc.2.1 (Or.inl rfl)
  | more n j f p r post k _ _ _ =>
    have hd := (pos hk).symm
    obtain ⟨hc,_⟩ := (semKMoreM m n j f p r post k _).mp hd
    rw [boundaryMore]
    exact callIterEvenLeafM hc.2.1 (subLeLeftM _ _)

#print axioms evalLegalM
#print axioms callLegalM
#print axioms retLegalM
end
end FiniteTrace.LazyNumeric


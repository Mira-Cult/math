import FiniteOrderCollapsing.PRA.LazyPRASemanticFinish
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1000000
namespace FiniteTrace.LazyNumeric
open Aperture.Bridge Aperture.Code Aperture.PRA Aperture.PRA.Packed Aperture.PRA.Packed.Rows
attribute [local instance] Classical.propDecidable
noncomputable section
variable {M : Type} [Ops M] [Model M]

def pathCostM (root p : M) := followM (S root) p
def callPathM (root p r fv xv : M) :=
 let q := pathCostM root p
 let c := P q
 let f := fieldM 1 c
 let x := fieldM 2 c
 q=callCostM f x ∧ verifyM (fieldM 1 r) f=S fv ∧ verifyM (fieldM 2 r) x=S xv

theorem callPathBuild {root p r fv xv f x : M} (hp : pathCostM root p=callCostM f x)
    (hf : verifyM (fieldM 1 r) f=S fv) (hx : verifyM (fieldM 2 r) x=S xv) : callPathM root p r fv xv := by
  unfold callPathM
  rw [hp,callCostM]
  dsimp only
  rw [predS]
  simp only [fieldNodeListM,List.getElem?_cons_zero,List.getElem?_cons_succ,Option.getD_some]
  exact ⟨rfl,hf,hx⟩

theorem callPathChild {root p r fv xv : M} (h : callPathM root p r fv xv) (i : M) :
    pathCostM root (prefixSlotM p i r)=callChildM fv xv i := by
  unfold callPathM at h
  dsimp only at h
  obtain ⟨hp,hf,hx⟩ := h
  unfold pathCostM
  rw [followSlotM]
  change (if pathCostM root p=Z then Z else nextM (P (pathCostM root p)) i r)=_
  rw [hp,callCostM,predS,ite_eq_right (Equations.nz _),nextE]
  simp only [fieldNodeListM,List.getElem?_cons_zero,List.getElem?_cons_succ,Option.getD_some,
    selectM,litEqIff,show 3≠0 by decide,show 3≠1 by decide,show 3≠2 by decide,ite_false,ite_true,eq_self]
  rw [hf,hx,predS,predS]
  simp only [Equations.nz,ite_false]

theorem callLeafM {root p r fv xv : M} (h : callPathM root p r fv xv) (hf : fieldM 0 fv=lit 1) :
    checkM root p r=O := by
  unfold callPathM at h
  dsimp only at h
  obtain ⟨hp,hv,hx⟩ := h
  apply checkAcceptM hp
  rw [leafE]
  simp only [fieldNodeListM,List.getElem?_cons_zero,List.getElem?_cons_succ,Option.getD_some,
    selectM,litEqIff,show 3≠0 by decide,show 3≠1 by decide,show 3≠2 by decide,ite_false,ite_true,eq_self]
  rw [hv,hx]
  simp only [Equations.nz,ite_false,predS,hf,eq_self,ite_true]

theorem familyChildM (h x i : M) :
    nextM (nodeM 4 [h,x]) i zeroReceiptM=callCostM (nodeM 5 [h,i]) (nodeM 0 [x]) := by
  rw [nextE]
  simp only [zeroReceiptM,fieldNodeListM,List.getElem?_cons_zero,List.getElem?_cons_succ,Option.getD_some,
    selectM,litEqIff,show 4≠0 by decide,show 4≠1 by decide,show 4≠2 by decide,show 4≠3 by decide,ite_false,ite_true,eq_self,addZ]

theorem callJoinChildM (h x : M) : callChildM (nodeM 3 [h]) x Z=familyCostM h x := by
  rw [callChildE]
  simp only [fieldNodeListM,List.getElem?_cons_zero,List.getElem?_cons_succ,Option.getD_some,selectM,
    litEqIff,show 3≠0 by decide,show 3≠1 by decide,show 3≠2 by decide,ite_false,ite_true,eq_self]
  simp only [show (Z:M)=lit 0 from rfl,eq_self,ite_true]

theorem pathJoinChildM {root p r h i x y n : M}
    (hp : callPathM root p r (nodeM 3 [h]) x)
    (hv : verifyM n (nodeM 5 [h,i])=S y) :
    callPathM root (prefixSlotM (prefixSlotM p Z r) i zeroReceiptM) (nodeM 0 [n,Z]) y x := by
  have h1 := callPathChild hp Z
  rw [callJoinChildM] at h1
  have h2 : pathCostM root (prefixSlotM (prefixSlotM p Z r) i zeroReceiptM)=callCostM (nodeM 5 [h,i]) (nodeM 0 [x]) :=
    takeSlotM h1 (familyChildM h x i)
  apply callPathBuild h2
  · simpa only [fieldNodeListM,List.getElem?_cons_zero,List.getElem?_cons_succ,Option.getD_some] using hv
  · simp only [fieldNodeListM,List.getElem?_cons_zero,List.getElem?_cons_succ,Option.getD_some,headReceiptM]

theorem wrapReturnE (r : M) : at1 wrapReturnPR r=nodeM 4 [r] := by
  unfold at1 wrapReturnPR
  simp only [mkPRE,List.map_cons,List.map_nil,Equations.proj,push,Fin.cases_zero]

theorem backJoinReturnM (h i n v x : M) (hv : verifyM n (nodeM 5 [h,i])=S v) :
    backM (nodeM 4 [nodeM 0 [h,i,n,v,x]]) (nodeM 3 [nodeM 3 [h],x])=S (nodeM 3 [v,x]) := by
  rw [backwardE]
  simp only [fieldNodeListM,List.getElem?_cons_zero,List.getElem?_cons_succ,Option.getD_some,
    selectM,litEqIff,show 4≠0 by decide,show 4≠1 by decide,show 4≠2 by decide,show 4≠3 by decide,ite_false,ite_true,eq_self,backJoinedM,hv]

def semOpenState (root p x out s : M) :=
 s=openShapeStateM (fieldM 1 s) (fieldM 2 s) (fieldM 3 s) (fieldM 4 s) (fieldM 5 s) ∧
 fieldM 2 s=x ∧ semW (fieldM 1 s) ∧
 callPathM root (appendM p (fieldM 4 s)) (fieldM 3 s) (majorM (fieldM 1 s)) x ∧
 backChainM (mapM wrapReturnPR (fieldM 5 s)) out=S (nodeM 3 [majorM (fieldM 1 s),x])

theorem semOpenBuild {root p x out w r suf ret : M}
    (hw : semW w) (hp : callPathM root (appendM p suf) r (majorM w) x)
    (hb : backChainM (mapM wrapReturnPR ret) out=S (nodeM 3 [majorM w,x])) :
    semOpenState root p x out (openShapeStateM w x r suf ret) := by
  unfold semOpenState openShapeStateM
  simp only [fieldNodeListM,List.getElem?_cons_zero,List.getElem?_cons_succ,Option.getD_some]
  exact ⟨trivial,trivial,hw,hp,hb⟩

theorem semOpenStep (root p x out s : M) (h : semOpenState root p x out s) :
    semOpenState root p x out (at1 openStepPR s) := by
  rw [openStepE]
  have hkeep := h
  obtain ⟨hself,he,hv,hp,hb⟩ := h
  let w := fieldM 1 s
  change semW w at hv
  generalize hw : w=w' at hv hp hb ⊢
  have hw' : fieldM 1 s=w' := hw
  rw [openNextM]
  rw [hw']
  cases semWInv w' hv with
  | num n =>
    simp only [fieldNodeListM,List.getElem?_cons_zero,Option.getD_some,litEqIff,show 0≠3 by decide,ite_false]
    exact hkeep
  | clos b env hec hcap =>
    simp only [fieldNodeListM,List.getElem?_cons_zero,Option.getD_some,litEqIff,show 1≠3 by decide,ite_false]
    exact hkeep
  | iter n f hf =>
    simp only [fieldNodeListM,List.getElem?_cons_zero,Option.getD_some,litEqIff,show 2≠3 by decide,ite_false]
    exact hkeep
  | join h i n child hc hrc =>
    simp only [fieldNodeListM,List.getElem?_cons_zero,List.getElem?_cons_succ,Option.getD_some,eq_self,ite_true]
    rw [he]
    rw [hw',majorNode3] at hp hb
    apply semOpenBuild hc
    · have hh := pathJoinChildM hp hrc
      rw [show prefixSlotM (prefixSlotM (appendM p (fieldM 4 s)) Z (fieldM 3 s)) i zeroReceiptM=
        appendM p (appendM (fieldM 4 s) (consN (nodeM 0 [Z,fieldM 3 s]) (consN (nodeM 0 [i,zeroReceiptM]) Z))) from by
          unfold prefixSlotM
          rw [appendAssocM,appendAssocM,appendConsM,appendNilM]] at hh
      exact hh
    · rw [mapConsM,wrapReturnE,backChainCons,backItemE,hb,predS,ite_eq_right (Equations.nz _)]
      exact backJoinReturnM _ _ _ _ _ hrc

theorem semOpenRun {root p f x r : M} (hf : semW f) (hp : callPathM root p r (majorM f) (majorM x)) :
    semOpenState root p (majorM x) (nodeM 3 [majorM f,majorM x]) (openM f x r) := by
  rw [openEM]
  refine Model.induction (fun i => semOpenState root p (majorM x) (nodeM 3 [majorM f,majorM x])
      (run openStepPR i (openShapeStateM f (majorM x) r Z Z)))
    (by unfold semOpenState semW semM callPathM pathCostM followM backChainM fieldM verifyM majorM openShapeStateM;pra_matrix)
    ?_ ?_ f
  · rw [runZ]
    apply semOpenBuild hf
    · rw [appendRightNilM];exact hp
    · rw [mapNilM,backChainNil]
  · intro i ih;rw [runS];exact semOpenStep _ _ _ _ _ ih

#print axioms callPathChild
#print axioms pathJoinChildM
#print axioms semOpenStep
#print axioms semOpenRun
end
end FiniteTrace.LazyNumeric


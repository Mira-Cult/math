import FiniteOrderCollapsing.PRA.LazyPRAModelReceipts
import PRALogic.ModelAutomation.PackedInduction
namespace FiniteTrace.LazyNumeric
open Aperture.Bridge Aperture.Code Aperture.PRA Aperture.PRA.Packed Aperture.PRA.Packed.Rows
attribute [local instance] Classical.propDecidable
noncomputable section
variable {M : Type} [Ops M] [Model M]

def mapScanStateM (f : PR 1) (i w a : M) := Aperture.PRA.Packed.run (mapStepPR f) i (pairN w a)
def mapScanAccM (f : PR 1) (i w a : M) := G (mapScanStateM f i w a)
theorem mapStepM (f : PR 1) (w a : M) :
    at1 (mapStepPR f) (pairN w a)=if w=Z then pairN w a else pairN (tail w) (consN (at1 f (head w)) a) := by
  unfold at1 mapStepPR
  simp only [chooseE,oneE,fE,push,Equations.proj,fstPair,Fin.cases_zero]
  by_cases h : w=Z
  · simp only [h,condZ,ite_true]
  · simp only [h,condNZ h,ite_false,pairE,tailE,headE,incE,oneE,fE,gE,Equations.proj,push,Fin.cases_zero,fstPair,sndPair]
    rfl

theorem mapScanRestM (f : PR 1) (i w a : M) : F (mapScanStateM f i w a)=drop i w := by
  refine Model.induction (fun j => F (mapScanStateM f j w a)=drop j w) (by unfold mapScanStateM drop;pra_matrix) ?_ ?_ i
  · rw [mapScanStateM,runZ,fstPair,dropZ]
  · intro j ih
    rw [mapScanStateM,runS]
    change F (at1 (mapStepPR f) (mapScanStateM f j w a))=_
    rw [←decodePair (mapScanStateM f j w a)]
    rw [ih,mapStepM,dropS]
    by_cases h : drop j w=Z
    · rw [h]
      simp only [eq_self,ite_true,fstPair,tail,predZ,sndZ]
    · rw [ite_eq_right (fun e => False.elim (h e)),fstPair]

theorem mapScanNextM (f : PR 1) (i w a : M) :
    mapScanAccM f (S i) w a =
      if drop i w=Z then mapScanAccM f i w a else consN (at1 f (slot i w)) (mapScanAccM f i w a) := by
  unfold mapScanAccM
  rw [mapScanStateM,runS]
  change G (at1 (mapStepPR f) (mapScanStateM f i w a))=_
  conv => lhs;rw [←decodePair (mapScanStateM f i w a)]
  rw [mapScanRestM,mapStepM]
  by_cases h : drop i w=Z
  · simp [h,sndPair]
  · simp [h,sndPair,slot]

theorem mapScanZeroM (f : PR 1) (w a : M) : mapScanAccM f Z w a=a := by rw [mapScanAccM,mapScanStateM,runZ,sndPair]
theorem mapScanStableM (f : PR 1) (w a : M) :
    at1 (mapStepPR f) (mapScanStateM f (width w) w a)=mapScanStateM f (width w) w a := by
  conv => lhs;rw [←decodePair (mapScanStateM f (width w) w a)]
  rw [mapScanRestM,widthEnd,mapStepM]
  simp only [eq_self,ite_true]
  have he := decodePair (mapScanStateM f (width w) w a)
  rw [mapScanRestM,widthEnd] at he
  exact he

theorem mapScanPadM (f : PR 1) {w a i : M} (h : width w≤ₚ i) :
    mapScanAccM f i w a=mapScanAccM f (width w) w a := by
  unfold mapScanAccM mapScanStateM
  exact congrArg G (pad rfl (mapScanStableM f w a) h)

theorem mapScanWidthM (f : PR 1) (w a i : M) (h : i≤ₚ width w) :
    width (mapScanAccM f i w a)=i ⊕ₚ width a := by
  revert h
  refine Model.induction (fun j => j≤ₚ width w → width (mapScanAccM f j w a)=j ⊕ₚ width a)
    (by unfold mapScanAccM mapScanStateM width;pra_matrix) ?_ ?_ i
  · intro _;rw [mapScanZeroM,addZero]
  · intro j ih h
    have hn := bounds.mp (show inBounds j w from h)
    rw [mapScanNextM,ite_eq_right (fun e => False.elim (hn e)),widthCons,ih (leTrans (leStep _) h),addSucc]

theorem mapScanAfterM (f : PR 1) {w a n j : M} (hn : n≤ₚ width w) (hj : j≤ₚ n) :
    drop j (mapScanAccM f n w a)=mapScanAccM f (n⊖ₚ j) w a := by
  revert hj
  refine Model.induction (fun j => j≤ₚ n → drop j (mapScanAccM f n w a)=mapScanAccM f (n⊖ₚ j) w a)
    (by unfold mapScanAccM mapScanStateM drop;pra_matrix) ?_ ?_ j
  · intro _;rw [dropZ,subZ]
  · intro j ih hj
    rw [dropS,ih (leTrans (leStep _) hj),ltDiff hj,mapScanNextM]
    have hl : n⊖ₚ S j <ₚ width w := leTrans (reflectLt hj) hn
    rw [ite_eq_right (fun e => False.elim ((bounds.mp hl) e)),tailCons]

theorem mapScanSlotFrontM (f : PR 1) {w a n j : M} (hn : n≤ₚ width w) (hj : j<ₚ n) :
    slot j (mapScanAccM f n w a)=at1 f (slot (n⊖ₚ S j) w) := by
  unfold slot
  rw [mapScanAfterM f hn (leTrans (leStep _) hj),ltDiff hj,mapScanNextM]
  have hl : n⊖ₚ S j<ₚ width w := leTrans (reflectLt hj) hn
  rw [ite_eq_right (fun e => False.elim ((bounds.mp hl) e)),headCons]
  rfl

def mapM (f : PR 1) (w : M) := at1 (mapAllPR f) w
theorem mapEqM (f : PR 1) (w : M) :
    mapM f w=scanAccM (width w) (mapScanAccM f (width w) w Z) Z := by
  unfold mapM at1 mapAllPR
  simp only [oneE,gE,twoE,iterE,pairE,Equations.proj,Equations.zero,push,Fin.cases_zero]
  change scanAccM w (mapScanAccM f w w Z) Z=_
  rw [mapScanPadM f (widthLe w)]
  have hw : width (mapScanAccM f (width w) w Z)=width w := by rw [mapScanWidthM f w Z _ (leR _),widthNil,addZ]
  rw [scanPadM (by rw [hw];exact widthLe w),hw]

theorem mapWidthM (f : PR 1) (w : M) : width (mapM f w)=width w := by
  rw [mapEqM,scanWidthM,widthNil,addZ]
  rw [mapScanWidthM f w Z _ (leR _),widthNil,addZ]
  exact leR _
theorem mapSlotM (f : PR 1) {w i : M} (h : i<ₚ width w) :
    slot i (mapM f w)=at1 f (slot i w) := by
  rw [mapEqM]
  have hw : width (mapScanAccM f (width w) w Z)=width w := by rw [mapScanWidthM f w Z _ (leR _),widthNil,addZ]
  rw [scanSlotFrontM (by rw [hw];exact leR _) h,mapScanSlotFrontM f (leR _) (reflectLt h),reflectTwice h]
theorem mapNilM (f : PR 1) : mapM f Z=(Z:M) := by
  apply sameRows
  · rw [mapWidthM]
  · intro i h
    rw [mapWidthM,widthNil] at h
    exact False.elim (noSuccZ _ h)
theorem mapConsM (f : PR 1) (a w : M) : mapM f (consN a w)=consN (at1 f a) (mapM f w) := by
  apply sameRows
  · rw [mapWidthM,widthCons,widthCons,mapWidthM]
  · intro i hi
    rw [mapWidthM] at hi
    rw [mapSlotM f hi]
    rcases casesZS i with h|⟨j,h⟩
    · rw [h,slotZ,slotZ]
    · rw [h,slotS,slotS,mapSlotM]
      rw [h,widthCons] at hi
      exact lePred hi

theorem mapAppendM (f : PR 1) (a b : M) :
    mapM f (appendM a b)=appendM (mapM f a) (mapM f b) := by
  apply sameRows
  · rw [mapWidthM,appendWidthM,appendWidthM,mapWidthM,mapWidthM]
  · intro i hi
    rw [mapWidthM] at hi
    rw [mapSlotM f hi]
    rcases leOrLt (width a) i with h|h
    · rw [appendSlotR h,appendSlotR (by rw [mapWidthM];exact h),mapWidthM,mapSlotM]
      rw [appendWidthM] at hi
      have he := invSub _ _ h
      rcases leOrLt (width b) (i⊖ₚ width a) with hh|hh
      · have hle := leAddLeft (width a) hh
        rw [he] at hle
        exact False.elim (notLT _ (leTrans hi hle))
      · exact hh
    · rw [appendSlotL h,appendSlotL (by rw [mapWidthM];exact h),mapSlotM f h]

theorem appendRightNilM (p : M) : appendM p Z=p := by
  apply sameRows
  · rw [appendWidthM,widthNil,addZ]
  · intro i h
    rw [appendWidthM,widthNil,addZ] at h
    exact appendSlotL h

theorem appendAssocM (p a b : M) : appendM (appendM p a) b=appendM p (appendM a b) := by
  let n := width p
  have h : ∀ i, i≤ₚ n → appendM (appendM (drop (n⊖ₚ i) p) a) b=appendM (drop (n⊖ₚ i) p) (appendM a b) := by
    refine Model.induction _ (by unfold n appendM drop;pra_matrix) ?_ ?_
    · intro _
      rw [subZ,show n=width p from rfl,widthEnd,appendNilM,appendNilM]
    · intro i ih h
      let j := n⊖ₚ S i
      have hn : drop j p≠Z := bounds.mp (reflectLt h)
      have he := consDecode hn
      change appendM (appendM (drop j p) a) b=appendM (drop j p) (appendM a b)
      rw [←he,appendConsM,appendConsM,appendConsM,←dropS]
      rw [show appendM (appendM (drop (S j) p) a) b=appendM (drop (S j) p) (appendM a b) from
        by simpa only [j,ltDiff h] using ih (leTrans (leStep _) h)]
  have he := h n (leR n)
  rw [subSelf,dropZ] at he
  exact he

theorem belowAppendExtM (p q a b : M) (h : LazyPRCompare.belowM p q=O) :
    LazyPRCompare.belowM (appendM p a) (appendM q b)=O := by
  let n := width p ⊕ₚ width q
  have ha : width p≤ₚ n := leParts _ _
  have hb : width q≤ₚ n := leParts' _ _
  have hh : ∀ i, i≤ₚ n → LazyPRCompare.belowM (drop (n⊖ₚ i) p) (drop (n⊖ₚ i) q)=O →
      LazyPRCompare.belowM (appendM (drop (n⊖ₚ i) p) a) (appendM (drop (n⊖ₚ i) q) b)=O := by
    refine Model.induction _ (by unfold n appendM LazyPRCompare.belowM drop;pra_matrix) ?_ ?_
    · intro _ h
      rw [subZ,stopped (widthEnd p) ha,LazyPRCompare.belowNilL] at h
      exact False.elim (Equations.nz _ h.symm)
    · intro i ih hi h
      let j := n⊖ₚ S i
      change LazyPRCompare.belowM (drop j p) (drop j q)=O at h
      change LazyPRCompare.belowM (appendM (drop j p) a) (appendM (drop j q) b)=O
      rcases splitWord (drop j p) with hp|⟨x,l,hp⟩
      · rw [hp,LazyPRCompare.belowNilL] at h
        exact False.elim (Equations.nz _ h.symm)
      · rcases splitWord (drop j q) with hq|⟨y,r,hq⟩
        · rw [hq,LazyPRCompare.belowNilR] at h
          exact False.elim (Equations.nz _ h.symm)
        · rw [hp,hq] at h ⊢
          rw [appendConsM,appendConsM]
          rcases leOrLt x y with he|he
          · rcases ltOrEq he with he|he
            · exact LazyPRCompare.belowConsLt _ _ _ _ he
            · subst y
              rw [LazyPRCompare.belowConsEq] at h ⊢
              have hl : drop (S j) p=l := by rw [dropS,hp,tailCons]
              have hr : drop (S j) q=r := by rw [dropS,hq,tailCons]
              have e : n⊖ₚ i=S j := ltDiff hi
              have hh := ih (leTrans (leStep _) hi)
              rw [e,hl,hr] at hh
              exact hh h
          · rw [LazyPRCompare.belowConsGt _ _ _ _ he] at h
            exact False.elim (Equations.nz _ h.symm)
  have he := hh n (leR n)
  rw [subSelf,dropZ,dropZ] at he
  exact he h

def tagsM (p : M) := mapM tagPR p
def prefixSlotM (p i r : M) := appendM p (consN (nodeM 0 [i,r]) Z)
def zeroReceiptM : M := nodeM 0 [Z,Z]
def geoBelowM (p q : M) := LazyPRCompare.belowM (tagsM p) (tagsM q)=O

theorem tagNodeM (i r : M) : at1 tagPR (nodeM 0 [i,r])=i := by
  unfold tagPR at1
  rw [fieldE',Equations.proj]
  change fieldM 1 (nodeM 0 [i,r])=_
  rw [fieldNodeListM];rfl

theorem tagsSlotM (p i r : M) : tagsM (prefixSlotM p i r)=appendM (tagsM p) (consN i Z) := by
  unfold tagsM prefixSlotM
  rw [mapAppendM,mapConsM,tagNodeM,mapNilM]

theorem geoBelowSlots (p i j r s : M) (h : i<ₚ j) : geoBelowM (prefixSlotM p i r) (prefixSlotM p j s) := by
  unfold geoBelowM
  rw [tagsSlotM,tagsSlotM]
  exact appendPrefixLtM _ _ _ _ _ h

theorem geoExtendLeft {p q : M} (h : geoBelowM p q) (r : M) : geoBelowM (appendM p r) q := by
  unfold geoBelowM tagsM at h ⊢
  rw [mapAppendM]
  have hh := belowAppendExtM _ _ (mapM tagPR r) Z h
  rw [appendRightNilM] at hh
  exact hh
theorem geoExtendRight {p q : M} (h : geoBelowM p q) (r : M) : geoBelowM p (appendM q r) := by
  unfold geoBelowM tagsM at h ⊢
  rw [mapAppendM]
  have hh := belowAppendExtM _ _ Z (mapM tagPR r) h
  rw [appendRightNilM] at hh
  exact hh

#print axioms geoExtendRight
#print axioms geoBelowSlots
#print axioms mapAppendM
end
end FiniteTrace.LazyNumeric


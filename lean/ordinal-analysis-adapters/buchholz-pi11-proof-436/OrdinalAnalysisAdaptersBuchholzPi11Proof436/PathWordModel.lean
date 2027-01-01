import OrdinalAnalysisAdaptersBuchholzPi11Proof436.LiteralStrongInductionReady
import ParameterFreeReadersCoding.RelativePathCode
import PRALogic.ModelAutomation.PackedCourse
set_option autoImplicit false
namespace Aperture.PRA.ParameterFreePathModel
open Aperture.Bridge Aperture.Code Aperture.PRA Aperture.PRA.Packed Aperture.PRA.Packed.Rows
open ParameterFreeReaders.PackedWords (reverseAppendStepPR reverseAppendPR appendPR lengthPR lengthStepPR)
open scoped Aperture.PRA.Packed
attribute [local instance] Classical.propDecidable
variable {M : Type} [Ops M] [Model M]
/-! Model-level packed paths. The bounded reverse scan argument is
adapted from the checked LazyPRAModelWords construction, but uses the
actual parameter-free reader reverseAppendPR, whose second scan fuel
is the reversed word itself. -/
def scanStateM (i w a : M) := Aperture.PRA.Packed.run reverseAppendStepPR i (pairN w a)
def scanAccM (i w a : M) := G (scanStateM i w a)
theorem reverseAppendStepPRM (w a : M) :
    at1 reverseAppendStepPR (pairN w a)=if w=Z then pairN w a else pairN (tail w) (consN (head w) a) := by
  unfold at1 reverseAppendStepPR
  simp only [chooseE,oneE,fE,push,Equations.proj,fstPair,Fin.cases_zero]
  by_cases h : w=Z
  · simp only [h,condZ,ite_true]
  · simp only [h,condNZ h,ite_false,pairE,tailE,headE,incE,oneE,fE,gE,Equations.proj,push,Fin.cases_zero,fstPair,sndPair]
    rfl

theorem scanRestM (i w a : M) : F (scanStateM i w a)=drop i w := by
  refine Model.induction (fun j => F (scanStateM j w a)=drop j w) (by unfold scanStateM drop;pra_matrix) ?_ ?_ i
  · rw [scanStateM,runZ,fstPair,dropZ]
  · intro j ih
    rw [scanStateM,runS]
    change F (at1 reverseAppendStepPR (scanStateM j w a))=_
    rw [←decodePair (scanStateM j w a)]
    rw [ih,reverseAppendStepPRM,dropS]
    by_cases h : drop j w=Z
    · rw [h]
      simp only [eq_self,ite_true,fstPair,tail,predZ,sndZ]
    · rw [ite_eq_right (fun e => False.elim (h e)),fstPair]

theorem scanNextM (i w a : M) :
    scanAccM (S i) w a =
      if drop i w=Z then scanAccM i w a else consN (slot i w) (scanAccM i w a) := by
  unfold scanAccM
  rw [scanStateM,runS]
  change G (at1 reverseAppendStepPR (scanStateM i w a))=_
  conv => lhs;rw [←decodePair (scanStateM i w a)]
  rw [scanRestM,reverseAppendStepPRM]
  by_cases h : drop i w=Z
  · simp [h,sndPair]
  · simp [h,sndPair,slot]

theorem scanZeroM (w a : M) : scanAccM Z w a=a := by rw [scanAccM,scanStateM,runZ,sndPair]

theorem scanStableM (w a : M) :
    at1 reverseAppendStepPR (scanStateM (width w) w a)=scanStateM (width w) w a := by
  conv => lhs;rw [←decodePair (scanStateM (width w) w a)]
  rw [scanRestM,widthEnd,reverseAppendStepPRM]
  simp only [eq_self,ite_true]
  have he := decodePair (scanStateM (width w) w a)
  rw [scanRestM,widthEnd] at he
  exact he

theorem scanPadM {w a i : M} (h : width w≤ₚ i) :
    scanAccM i w a=scanAccM (width w) w a := by
  unfold scanAccM scanStateM
  exact congrArg G (pad rfl (scanStableM w a) h)

theorem scanWidthM (w a i : M) (h : i≤ₚ width w) :
    width (scanAccM i w a)=i ⊕ₚ width a := by
  revert h
  refine Model.induction (fun j => j≤ₚ width w → width (scanAccM j w a)=j ⊕ₚ width a)
    (by unfold scanAccM scanStateM width;pra_matrix) ?_ ?_ i
  · intro _;rw [scanZeroM,addZero]
  · intro j ih h
    have hn := bounds.mp (show inBounds j w from h)
    rw [scanNextM,ite_eq_right (fun e => False.elim (hn e)),widthCons,ih (leTrans (leStep _) h),addSucc]

theorem scanAfterM {w a n j : M} (hn : n≤ₚ width w) (hj : j≤ₚ n) :
    drop j (scanAccM n w a)=scanAccM (n⊖ₚ j) w a := by
  revert hj
  refine Model.induction (fun j => j≤ₚ n → drop j (scanAccM n w a)=scanAccM (n⊖ₚ j) w a)
    (by unfold scanAccM scanStateM drop;pra_matrix) ?_ ?_ j
  · intro _;rw [dropZ,subZ]
  · intro j ih hj
    rw [dropS,ih (leTrans (leStep _) hj),ltDiff hj,scanNextM]
    have hl : n⊖ₚ S j <ₚ width w := leTrans (reflectLt hj) hn
    rw [ite_eq_right (fun e => False.elim ((bounds.mp hl) e)),tailCons]

theorem scanSlotFrontM {w a n j : M} (hn : n≤ₚ width w) (hj : j<ₚ n) :
    slot j (scanAccM n w a)=slot (n⊖ₚ S j) w := by
  unfold slot
  rw [scanAfterM hn (leTrans (leStep _) hj),ltDiff hj,scanNextM]
  have hl : n⊖ₚ S j<ₚ width w := leTrans (reflectLt hj) hn
  rw [ite_eq_right (fun e => False.elim ((bounds.mp hl) e)),headCons]
  rfl

theorem scanSlotBackM {w a n j : M} (hn : n≤ₚ width w) (hj : n≤ₚ j) :
    slot j (scanAccM n w a)=slot (j⊖ₚ n) a := by
  unfold slot
  have he := dropPlus n (j⊖ₚ n) (scanAccM n w a)
  rw [invSub _ _ hj,scanAfterM hn (leR n),subSelf,scanZeroM] at he
  rw [he]

def revAppendM (w a : M) := at2 reverseAppendPR w a
theorem revAppendEqM (w a : M) : revAppendM w a=scanAccM (width w) w a := by
  unfold revAppendM at2 reverseAppendPR
  simp only [oneE,gE,twoE,iterE,pairE,Equations.proj,push,Fin.cases_zero]
  change scanAccM w w a=_
  exact scanPadM (widthLe w)

def appendM (l r : M) := at2 appendPR l r
theorem appendEqM (l r : M) :
    appendM l r=scanAccM (width l) (scanAccM (width l) l Z) r := by
  unfold appendM at2 appendPR
  simp only [twoE,Equations.proj,Equations.zero,push,Fin.cases_zero]
  change revAppendM (revAppendM l Z) r=_
  rw [revAppendEqM,revAppendEqM]
  have hw : width (scanAccM (width l) l Z)=width l := by
    rw [scanWidthM l Z _ (leR _),widthNil,addZ]
  rw [hw]

theorem appendWidthM (l r : M) : width (appendM l r)=width l ⊕ₚ width r := by
  rw [appendEqM,scanWidthM]
  rw [scanWidthM l Z _ (leR _),widthNil,addZ]
  exact leR _

theorem appendSlotL {l r j : M} (h : j<ₚ width l) :
    slot j (appendM l r)=slot j l := by
  rw [appendEqM]
  have hw : width (scanAccM (width l) l Z)=width l := by rw [scanWidthM l Z _ (leR _),widthNil,addZ]
  rw [scanSlotFrontM (by rw [hw];exact leR _) h,scanSlotFrontM (leR _) (reflectLt h),reflectTwice h]

theorem appendSlotR {l r j : M} (h : width l≤ₚ j) :
    slot j (appendM l r)=slot (j⊖ₚ width l) r := by
  rw [appendEqM]
  have hw : width (scanAccM (width l) l Z)=width l := by rw [scanWidthM l Z _ (leR _),widthNil,addZ]
  rw [scanSlotBackM (by rw [hw];exact leR _) h]

theorem appendNilM (r : M) : appendM Z r=r := by
  apply sameRows
  · rw [appendWidthM,widthNil,addZero]
  · intro i _
    rw [appendSlotR (by rw [widthNil]; exact leZ _),widthNil,subZ]

theorem appendConsM (a l r : M) : appendM (consN a l) r=consN a (appendM l r) := by
  apply sameRows
  · rw [appendWidthM,widthCons,addSucc,widthCons,appendWidthM]
  · intro i _
    rcases casesZS i with e|⟨j,e⟩
    · rw [e,appendSlotL (by rw [widthCons];exact leSucc (leZ _)),slotZ,slotZ]
    · rcases leOrLt (width l) j with h|h
      · rw [e,appendSlotR (by rw [widthCons];exact leSucc h),widthCons,subSS,slotS,appendSlotR h]
      · rw [e,appendSlotL (by rw [widthCons];exact leSucc h),slotS,slotS,appendSlotL h]


def lengthStateM (i w : M) := Aperture.PRA.Packed.run lengthStepPR i (pairN w Z)
theorem lengthStepM (w a : M) :
    at1 lengthStepPR (pairN w a)=if w=Z then pairN w a else pairN (tail w) (S a) := by
  unfold at1 lengthStepPR
  simp only [chooseE,oneE,fE,push,Equations.proj,fstPair,Fin.cases_zero]
  by_cases h : w=Z
  · simp only [h,condZ,ite_true]
  · simp only [h,condNZ h,ite_false,pairE,tailE,incE,oneE,fE,gE,Equations.proj,push,Fin.cases_zero,fstPair,sndPair]

theorem lengthStateExactM (i w : M) :
    lengthStateM i w=pairN (drop i w) (at2 countCode i w) := by
  refine Model.induction (fun j => lengthStateM j w=pairN (drop j w) (at2 countCode j w))
    (by unfold lengthStateM drop;pra_matrix) ?_ ?_ i
  · rw [lengthStateM,runZ,dropZ,countZ]
  · intro j ih
    rw [lengthStateM,runS]
    change at1 lengthStepPR (lengthStateM j w)=_
    rw [ih,lengthStepM,dropS,countS]
    by_cases h : drop j w=Z
    · simp only [h,eq_self,ite_true,condZ,tail,predZ,sndZ]
    · rw [ite_eq_right (fun e=>False.elim (h e)),condNZ h]

theorem lengthM (w : M) : at1 lengthPR w=width w := by
  unfold at1 lengthPR
  simp only [oneE,twoE,gE,pairE,Equations.proj,push,Fin.cases_zero,Equations.zero]
  change G (lengthStateM w w)=_
  rw [lengthStateExactM,sndPair,widthE]

open ParameterFreeReaders.Buchholz.ID.ND (pathLookupPR pathSingletonPR pathExtendPR)
theorem pathLookupM (w j : M) : at2 pathLookupPR w j=slot j w := by
  unfold at2 pathLookupPR slot drop run
  simp only [headE,twoE,Equations.proj,push,Fin.cases_zero]
  rfl

theorem pathSingletonM (x : M) : at1 pathSingletonPR x=consN x Z := by
  unfold at1 pathSingletonPR
  rw [incE,pairE,Equations.proj,Equations.zero]
  rfl

theorem pathExtendM (w x : M) : at2 pathExtendPR w x=appendM w (consN x Z) := by
  unfold at2 pathExtendPR
  simp only [twoE,oneE,Equations.proj,push,Fin.cases_zero]
  change appendM w (at1 pathSingletonPR x)=_
  rw [pathSingletonM]

#print axioms lengthM
#print axioms pathLookupM
#print axioms pathExtendM
#print axioms appendWidthM
#print axioms appendSlotL
#print axioms appendSlotR
end Aperture.PRA.ParameterFreePathModel

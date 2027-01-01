import ParameterFreeReadersCoding.PackedWordAlgebra
import OrdinalAnalysisAdaptersGoodsteinMathlib436.NativeAlphabetPrefixModel

/-! Literal packed-word length and entry arithmetic, holding in every PRA
number model. The ordinal comparison itself has set parameters and is
handled by the object-ACA0 layer. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 500000
namespace L2Logic.OmegaExponent.WordModel
open Aperture Bridge Code
open Aperture.PRA Aperture.PRA.Packed Aperture.PRA.Packed.Rows
open scoped Aperture.PRA.Packed
open ParameterFreeReaders.PackedWords
open OrdinalProperties.Goodstein.Model
open BeeperPA.Ordinal.Coding.Model
variable {M:Type}[Ops M][Aperture.PRA.Model M]
attribute [local instance] Classical.propDecidable

def lenState (k w:M):M := run lengthStepPR k (pairN w Z)
def lengthM (w:M):M := at1 lengthPR w

theorem lengthStepModel (s:M):
    at1 lengthStepPR s=if F s=Z then s else pairN (tail (F s)) (S (G s)):=by
  unfold at1 lengthStepPR
  rw [chooseE,oneE,Equations.proj,pairE,tailE,oneE,Equations.proj,incE,oneE,Equations.proj]
  change cond (F s) s (pairN (tail (F s)) (S (G s)))=_
  by_cases h:F s=Z
  · rw [ite_eq_left h,h,condZ]
  · rw [ite_eq_right h,condNZ h]

theorem lengthMExact (w:M):lengthM w=G (lenState w w):=by
  unfold lengthM lengthPR lenState at1
  rw [oneE,twoE,Equations.proj,pairE,Equations.proj,Equations.zero,iterE]
  rfl

theorem lenStateZ (w:M):lenState Z w=pairN w Z:=runZ _ _
theorem lenStateS (k w:M):lenState (S k) w=at1 lengthStepPR (lenState k w):=
  runS _ _ _

theorem lenStateFirst (k w:M):F (lenState k w)=drop k w:=by
  refine Model.induction (fun i=>F (lenState i w)=drop i w)
    (by unfold lenState drop;pra_matrix) ?_ ?_ k
  · rw [lenStateZ,fstPair,dropZ]
  · intro i ih
    rw [lenStateS,lengthStepModel,dropS,←ih]
    by_cases z:F (lenState i w)=Z
    · rw [ite_eq_left z,z,tailZeroM]
    · rw [ite_eq_right z,fstPair]

theorem lenCountLive (k w:M)(h:drop k w≠Z):G (lenState k w)=k:=by
  refine Model.induction (fun i=>drop i w≠Z→G (lenState i w)=i)
    (by unfold lenState drop;pra_matrix) ?_ ?_ k h
  · intro _;rw [lenStateZ,sndPair]
  · intro i ih nz
    have old:drop i w≠Z:=by intro e;rw [dropS,e,tailZeroM] at nz;exact nz rfl
    rw [lenStateS,lengthStepModel,ite_eq_right (fun e=>old ((lenStateFirst i w).symm.trans e)),sndPair,ih old]

theorem lenCountBound (k w:M):G (lenState k w)≤ₚk:=by
  refine Model.induction (fun i=>G (lenState i w)≤ₚi)
    (by unfold lenState LEq;pra_matrix) ?_ ?_ k
  · rw [lenStateZ,sndPair];exact leR _
  · intro i ih
    rw [lenStateS,lengthStepModel]
    by_cases z:F (lenState i w)=Z
    · rw [ite_eq_left z];exact leTrans ih (leStep _)
    · rw [ite_eq_right z,sndPair];exact leSucc ih

theorem countRunMono (k s:M):G s ≤ₚ G (run lengthStepPR k s) := by
  refine Model.induction (fun j=>G s≤ₚG (run lengthStepPR j s))
    (by unfold LEq;pra_matrix) ?_ ?_ k
  · rw [runZ];exact leR _
  · intro j ih
    rw [runS,lengthStepModel]
    by_cases z:F (run lengthStepPR j s)=Z
    · rw [ite_eq_left z];exact ih
    · rw [ite_eq_right z,sndPair];exact leTrans ih (leStep _)

theorem lenCountMono (k l w:M)(h:k≤ₚl):G (lenState k w)≤ₚG (lenState l w):=by
  have e:=runPlus lengthStepPR k (l⊖ₚk) (pairN w Z)
  rw [invSub _ _ h] at e
  unfold lenState
  rw [e]
  exact countRunMono _ _

theorem lenLive (i w:M):i<ₚlengthM w↔drop i w≠Z:=by
  constructor
  · intro h z
    rw [lengthMExact] at h
    have le:=lenCountBound w w
    have iw:i<ₚw:=leTrans h le
    have frozen:at1 lengthStepPR (lenState i w)=lenState i w:=by
      rw [lengthStepModel,lenStateFirst,ite_eq_left z]
    have eq:lenState w w=lenState i w:=pad (h:=rfl) frozen (leTrans (leStep _) iw)
    rw [eq] at h
    exact notLT _ (leTrans h (lenCountBound i w))
  · intro nz
    have iw:=dropBound w i nz
    have e := lenCountLive i w nz
    have next:G (lenState (S i) w)=S i:=by
      rw [lenStateS,lengthStepModel,ite_eq_right (fun z=>nz ((lenStateFirst i w).symm.trans z)),sndPair,e]
    rw [lengthMExact]
    have mono:=lenCountMono (S i) w w iw
    rwa [next] at mono

theorem lengthZero : lengthM (Z:M)=Z:=by
  rw [lengthMExact,lenStateZ,sndPair]

#print axioms lenLive
end L2Logic.OmegaExponent.WordModel

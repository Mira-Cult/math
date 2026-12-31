import OrdinalAnalysisAdaptersGoodsteinMathlib436.NativeGoodsteinTowerCut
import OrdinalAnalysisAdaptersGoodsteinMathlib436.AlphabetFormula

set_option autoImplicit false
set_option warningAsError true
namespace OrdinalProperties.Goodstein.Model
open Aperture Bridge Code
open Aperture.PRA Aperture.PRA.Packed Aperture.PRA.Packed.Rows
open scoped Aperture.PRA.Packed
open BeeperPA.Ordinal.Coding BeeperPA.Ordinal.Coding.Model
open FiniteTrace.PRCourse
open OrdinalProperties.Goodstein.Coded
variable {M:Type} [Ops M] [Aperture.PRA.Model M]
attribute [local instance] Classical.propDecidable

def depthM (a:M):=at1 depthCode a
def domainM (j a:M):=at2 domainCode j a

theorem depthZero : depthM (Z:M)=Z:=by
  unfold depthM depthCode
  change courseM depthStep Z=Z
  rw [courseEqM]
  unfold at2 depthStep
  rw [chooseE,Equations.proj]
  change cond Z _ _=_
  rw [condZ,Equations.zero]

theorem depthCons (e r:M):depthM (consN e r)=
    if S (depthM e)<ₚdepthM r then depthM r else S (depthM e):=by
  unfold depthM depthCode
  change courseM depthStep (consN e r)=_
  rw [courseEqM]
  let q:=consN e r
  let tab:=tableM depthStep q
  have ex:at2 currentExp q tab=e:=by unfold currentExp expCode at2;rw [oneE,oneE,predE,Equations.proj];change F (P (consN e r))=e;rw [consN,predS,fstPair]
  have tl:at2 currentTail q tab=r:=by unfold currentTail tailCode at2;rw [oneE,oneE,predE,Equations.proj];change G (P (consN e r))=r;rw [consN,predS,sndPair]
  have he:at2 currentExp q tab<ₚq:=by rw [ex];exact leSucc (fstSmall e r)
  have hr:at2 currentTail q tab<ₚq:=by rw [tl];exact leSucc (sndSmall e r)
  change at2 depthStep q tab=_
  unfold at2 depthStep
  rw [chooseE,Equations.proj]
  change cond q _ _=_
  rw [show cond q _ _=_ from condS (pairN e r) _ _]
  have ee:at2 (inc (prev currentExp)) q tab=S (courseM depthStep e):=by
    unfold at2
    rw [incE]
    change S (at2 (prev currentExp) q tab)=_
    rw [prevCorrectM depthStep currentExp q he,ex]
  have er:at2 (prev currentTail) q tab=courseM depthStep r:=by
    rw [prevCorrectM depthStep currentTail q hr,tl]
  change at2 (maxCode (inc (prev currentExp)) (prev currentTail)) q tab=
    if S (courseM depthStep e)<ₚcourseM depthStep r then courseM depthStep r else S (courseM depthStep e)
  unfold maxCode at2
  by_cases h:S (courseM depthStep e)<ₚcourseM depthStep r
  · rw [ltIfYes _ _ _ _ _ (by change at2 (inc (prev currentExp)) q tab<ₚat2 (prev currentTail) q tab;rw [ee,er];exact h)]
    rw [show eval (prev currentTail) (push q (push tab Fin.elim0))=courseM depthStep r from er,ite_eq_left h]
  · have rev:courseM depthStep r≤ₚS (courseM depthStep e):=(leOrLt _ _).resolve_right h
    rw [ltIfNo _ _ _ _ _ (by change at2 (prev currentTail) q tab≤ₚat2 (inc (prev currentExp)) q tab;rw [ee,er];exact rev)]
    rw [show eval (inc (prev currentExp)) (push q (push tab Fin.elim0))=S (courseM depthStep e) from ee,ite_eq_right h]

theorem depthConsLe (j e r:M):
    depthM (consN e r)≤ₚj↔S (depthM e)≤ₚj∧depthM r≤ₚj:=by
  rw [depthCons]
  by_cases h:S (depthM e)<ₚdepthM r
  · rw [ite_eq_left h]
    exact ⟨fun l=>⟨leTrans (leTrans (leStep _) h) l,l⟩,fun l=>l.2⟩
  · rw [ite_eq_right h]
    have h':depthM r≤ₚS (depthM e):=(leOrLt _ _).resolve_right h
    exact ⟨fun l=>⟨l,leTrans h' l⟩,fun l=>l.1⟩

theorem validBoolean (a:M):validM a=Z∨validM a=O:=by
  by_cases z:a=Z
  · rw [z,validZero];exact Or.inr rfl
  · rw [consParts a z,validCons]
    split
    · exact Or.inl rfl
    · split
      · exact Or.inl rfl
      · split
        · exact Or.inr rfl
        · split
          · exact Or.inr rfl
          · exact Or.inl rfl

theorem validParts (e r:M)(v:validM (consN e r)=O):
    validM e=O∧validM r=O∧(r=Z∨lessM e (F (P r))=Z):=by
  rw [validCons] at v
  have ez:validM e≠Z:=by intro z;rw [ite_eq_left z] at v;exact Equations.nz _ v.symm
  rw [ite_eq_right ez] at v
  have rz:validM r≠Z:=by intro z;rw [ite_eq_left z] at v;exact Equations.nz _ v.symm
  rw [ite_eq_right rz] at v
  refine ⟨(validBoolean _).resolve_left ez,(validBoolean _).resolve_left rz,?_⟩
  by_cases z:r=Z
  · exact Or.inl z
  · rw [ite_eq_right z] at v
    by_contra no
    rw [ite_eq_right (fun e=>no (Or.inr e))] at v
    exact Equations.nz _ v.symm

theorem pairStrictLeft (a b j:M)(lt:a<ₚb):
    pairN a j<ₚpairN b j:=by
  have h:S (a⊕ₚj)≤ₚb⊕ₚj:=by rw [←addSucc];exact leAddRight lt j
  have tr: S (tri (a⊕ₚj))≤ₚtri (b⊕ₚj):=by
    apply leTrans _ (triMono h)
    rw [triS];exact leSucc (leParts _ _)
  unfold pairN
  change S (tri (a⊕ₚj)⊕ₚj)≤ₚtri (b⊕ₚj)⊕ₚj
  rw [←addSucc];exact leAddRight tr j

theorem domainCheckIff (j a:M):
    domainM j a=O↔validM a=O∧depthM a≤ₚj:=by
  unfold domainM at2 domainCode
  rw [chooseE,oneE,Equations.proj,Equations.zero]
  change cond (validM a) Z _=O↔_
  by_cases z:validM a=Z
  · rw [z,condZ]
    simp [show (Z:M)≠O from fun h=>Equations.nz _ h.symm]
  · rw [condNZ z]
    have v:validM a=O:=(validBoolean _).resolve_left z
    rw [v]
    simp only [true_and]
    by_cases l:depthM a≤ₚj
    · rw [ltIfNo _ _ _ _ _ (by rw [oneE,Equations.proj,Equations.proj];exact l),constE]
      simp [l,O];rfl
    · have h:j<ₚdepthM a:=(leOrLt _ _).resolve_left l
      rw [ltIfYes _ _ _ _ _ (by rw [oneE,Equations.proj,Equations.proj];exact h),Equations.zero]
      simp [l,show (Z:M)≠O from fun h=>Equations.nz _ h.symm]

#print axioms depthConsLe
#print axioms validParts
#print axioms domainCheckIff
end OrdinalProperties.Goodstein.Model

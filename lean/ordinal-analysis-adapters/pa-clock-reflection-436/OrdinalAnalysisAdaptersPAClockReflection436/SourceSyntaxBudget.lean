import OrdinalAnalysisAdaptersPAClockReflection436.ResourceScale
import OrdinalAnalysisAdaptersPAClockReflection436.SourceMPGenInversion
import OrdinalAnalysisAdaptersPAModel436.PALogicalSize
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 6000000
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
namespace PALogic.Spec.PA.NumericSyntax.Model
open Aperture.Bridge Aperture.Code Aperture.PRA Aperture.PRA.Packed
open Aperture.PRA.Packed.Course Aperture.PRA.Packed.WordIndex
open scoped Aperture.PRA.Packed
variable {M:Type}[Ops M][Aperture.PRA.Model M]
attribute [local instance] Classical.propDecidable

/-- Literal Cantor pair bounds, not a bound on an extensional
representation. Every formula skeleton has size bounded by its raw
code plus one, even where an atom has code zero. -/
theorem pairSumBound (a b:M):a⊕ₚb≤ₚpairN a b:=leTrans (triSelf _) (leParts _ _)

theorem logicalSizeRawBound : ∀ n:M,at1 formHeightPR n≠Z→at1 logicalSizePR n≤ₚS n := by
  apply strongQF (fun n:M=>at1 formHeightPR n≠Z→at1 logicalSizePR n≤ₚS n)
    (by unfold LEq;pra_matrix)
  intro n ih hv
  let k:=F n
  let a:=G n
  let b:=F a
  let c:=G a
  have hp:pairN k a=n:=decodePair _
  have hd:pairN b c=a:=decodePair _
  by_cases h0:k=Z
  · rw [←hp,h0,←hd]
    change at1 logicalSizePR (pairN (lit 0) (pairN b c))≤ₚ_
    rw [logicalSizeAtom 0 _ _ (.inl rfl)]
    exact leSucc (leZ _)
  by_cases h1:k=lit 1
  · rw [←hp,h1,←hd,logicalSizeAtom 1 _ _ (.inr rfl)]
    exact leSucc (leZ _)
  by_cases h3:k=lit 3
  · have hb:b<ₚn:=by rw [←hp,←hd];exact leTrans (leSucc (fstSmall _ _)) (rightStrict _ _ h0)
    have hc:c<ₚn:=by rw [←hp,←hd];exact leTrans (leSucc (sndSmall _ _)) (rightStrict _ _ h0)
    rw [←hp,h3,←hd,formImp] at hv
    obtain ⟨vb,vc⟩:=(bPos _ _).mp hv
    have sb:=ih b hb vb
    have sc:=ih c hc vc
    have ss:at1 logicalSizePR b⊕ₚat1 logicalSizePR c≤ₚS b⊕ₚS c:=
      leTrans (leAddRight sb _) (leAddLeft _ sc)
    rw [←hp,h3,←hd,logicalSizeImp]
    apply leTrans (leSucc ss)
    rw [addSucc,addS]
    have e: S (S (S (b⊕ₚc)))≤ₚpairN (lit 3) (pairN b c):=by
      have d:=leAddLeft (lit 3:M) (pairSumBound b c)
      change S (S (S Z))⊕ₚ(b⊕ₚc)≤ₚS (S (S Z))⊕ₚpairN b c at d
      simp only [addSucc,addZero] at d
      have t:=pairSumBound (lit 3:M) (pairN b c)
      change S (S (S Z))⊕ₚpairN b c≤ₚ_ at t
      simp only [addSucc,addZero] at t
      exact leTrans d t
    exact leTrans e (leStep _)
  by_cases h4:k=lit 4
  · have ha:a<ₚn:=by rw [←hp];exact rightStrict _ _ h0
    rw [←hp,h4,formNeg] at hv
    have sa:=ih a ha ((uPos _).mp hv)
    rw [←hp,h4,logicalSizeNeg]
    have e:=ha; rw [←hp,h4] at e
    exact leSucc (leTrans sa e)
  by_cases h5:k=lit 5
  · have hc:c<ₚn:=by rw [←hp,←hd];exact leTrans (leSucc (sndSmall _ _)) (rightStrict _ _ h0)
    rw [←hp,h5,←hd,formAll] at hv
    have sc:=ih c hc ((uPos _).mp hv)
    rw [←hp,h5,←hd,logicalSizeAll]
    have e:=hc; rw [←hp,h5,←hd] at e
    exact leSucc (leTrans sc e)
  exact False.elim (hv (hp ▸ formOther k a h0 h1 h3 h4 h5))

end PALogic.Spec.PA.NumericSyntax.Model
namespace PALogic.Spec.PA.Certificate.NumericalCheck.Model
open Aperture.Bridge Aperture.Code Aperture.PRA Aperture.PRA.Packed
open Aperture.PRA.Packed.Rows Aperture.PRA.Packed.Course Aperture.PRA.Packed.WordIndex
open PALogic.Spec.PA.NumericSyntax PALogic.Spec.PA.NumericSyntax.Model
open scoped Aperture.PRA.Packed
variable {M:Type}[Ops M][Aperture.PRA.Model M]
attribute [local instance] Classical.propDecidable

theorem codeHeadBound (w:M):head w≤ₚw := by
  rcases splitWord w with z|⟨a,r,z⟩
  · rw [z,head,predZ,fstZ];exact leZ _
  · rw [z,headCons];exact leTrans (fstSmall _ _) (leStep _)

theorem codeTailBound (w:M):tail w≤ₚw := by
  rcases splitWord w with z|⟨a,r,z⟩
  · rw [z,tail,predZ,sndZ];exact leZ _
  · rw [z,tailCons];exact leTrans (sndSmall _ _) (leStep _)

theorem wordGetBound (i w:M):at2 wordGetDPR i w≤ₚw := by
  rw [wordGetE]
  apply leTrans (codeHeadBound _)
  apply Model.induction (fun i=>Aperture.PRA.Packed.run tails i w≤ₚw)
    (by unfold LEq Aperture.PRA.Packed.run;pra_matrix)
  · rw [runZ];exact leR _
  · intro j ih
    rw [runS]
    unfold at1 tails
    rw [tailE,Equations.proj]
    exact leTrans (codeTailBound _) ih

theorem sourceFieldRawBound (i:Nat)(d:M):sourceField i d≤ₚG d := by
  unfold sourceField sourceFieldPR at1
  simp only [twoE,constE,oneE,gE]
  have e:=sndSmall (F (G d)) (G (G d));rw [decodePair] at e
  exact leTrans (wordGetBound (lit i) (G (G d))) e

theorem sourceFieldLogicalBound (i:Nat)(d:M)(v:VForm (sourceField i d)):
    at1 logicalSizePR (G (sourceField i d))≤ₚS (G d) := by
  have e:=sndSmall (F (sourceField i d)) (G (sourceField i d));rw [decodePair] at e
  exact leTrans (logicalSizeRawBound _ ((vFormIff _).mp v).2)
    (leSucc (leTrans e (sourceFieldRawBound i d)))

#print axioms logicalSizeRawBound
#print axioms sourceFieldLogicalBound
end PALogic.Spec.PA.Certificate.NumericalCheck.Model

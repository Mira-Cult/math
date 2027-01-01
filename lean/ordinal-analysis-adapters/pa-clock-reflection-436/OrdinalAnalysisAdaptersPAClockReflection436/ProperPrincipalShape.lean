import OrdinalAnalysisAdaptersPAClockReflection436.ReductionMatching
import OrdinalAnalysisAdaptersPAClockReflection436.ProperSequentCheck
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 6000000
set_option linter.unusedTactic false
set_option linter.unusedSimpArgs false
namespace PALogic.Spec.PA.Signed.Preproof
open Aperture.Bridge Aperture.Code Aperture.PRA Aperture.PRA.Packed
open PALogic.Spec.PA.Signed PALogic.Spec.PA.NumericSyntax PALogic.Spec.PA.NumericSyntax.Model
open scoped Aperture.PRA.Packed
variable {M:Type}[Ops M][Model M]
attribute [local instance] Classical.propDecidable
private theorem litNe (a b:Nat)(h:a≠b):(lit a:M)≠lit b:=fun e=>h (litInjective _ _ e)

theorem viewTagRead (A i:M):viewTag A i=
  if F A<ₚlit 2 then
    if F (G A)=lit 3 then cond (F A) (lit 2) O
    else if F (G A)=lit 4 then lit 5
    else if F (G A)=lit 5 then cond (F A) (lit 3) (lit 4)
    else Z
  else Z := by
  unfold viewTag principalM principalPR at2
  dsimp only
  by_cases sg:F A<ₚlit 2
  · rw [ltIfYes _ _ _ _ _ (by simp only [oneE,Equations.proj,constE,fE];exact sg),ite_eq_left sg]
    simp only [eqIfE',chooseE,oneE,twoE,Equations.proj,constE,Equations.zero,pairE,principalNode,fE,gE]
    have e0:push A (push i Fin.elim0) 0=A:=rfl
    rw [e0]
    by_cases h3:F (G A)=lit 3
    · rw [ite_eq_left h3,ite_eq_left h3]
      by_cases z:F A=Z
      · rw [z,condZ,condZ,fstPair]
      · rw [condNZ z,condNZ z,fstPair]; rfl
    · rw [ite_eq_right h3,ite_eq_right h3]
      by_cases h4:F (G A)=lit 4
      · rw [ite_eq_left h4,ite_eq_left h4,fstPair]
      · rw [ite_eq_right h4,ite_eq_right h4]
        by_cases h5:F (G A)=lit 5
        · rw [ite_eq_left h5,ite_eq_left h5]
          by_cases z:F A=Z
          · rw [z,condZ,condZ,fstPair]
          · rw [condNZ z,condNZ z,fstPair]
        · rw [ite_eq_right h5,ite_eq_right h5,fstZ]
  · rw [ltIfNo _ _ _ _ _ (by simp only [oneE,Equations.proj,constE,fE];exact (leOrLt _ _).resolve_right sg),
      ite_eq_right sg,Equations.zero,fstZ]

theorem viewTagInvariant (A i j:M):viewTag A i=viewTag A j := by rw [viewTagRead,viewTagRead]

theorem viewPositiveSign (A i:M)(h:viewTag A i≠Z):F A<ₚlit 2 := by
  rw [viewTagRead] at h
  by_cases z:F A<ₚlit 2
  · exact z
  · rw [ite_eq_right z] at h
    exact False.elim (h rfl)

theorem viewNotResource (A i:M)(h:viewTag A i≠Z):F A≠lit 3∧F A≠lit 2 := by
  have s:=viewPositiveSign A i h
  exact ⟨fun e=>notLT _ (by rw [e] at s;exact leTrans (leStep _) s),
    fun e=>notLT _ (by rw [e] at s;exact s)⟩

theorem viewTagNegation (A i:M)(h:signedValid A)(nt:viewTag A i=lit 5):
    ∃ a, A=rawPos (pairN (lit 4) a)∨A=rawNeg (pairN (lit 4) a) := by
  have s:=viewPositiveSign A i (fun e=>litNe 5 0 (by decide) (nt.symm.trans e))
  have e:pairN (F A) (G A)=A:=decodePair _
  have aeq:pairN (F (G A)) (G (G A))=G A:=decodePair _
  have t:F (G A)=lit 4:=by
    rw [viewTagRead,ite_eq_left s] at nt
    by_cases h3:F (G A)=lit 3
    · rw [ite_eq_left h3] at nt
      by_cases z:F A=Z
      · rw [z,condZ] at nt;exact False.elim (litNe 2 5 (by decide) nt)
      · rw [condNZ z] at nt;exact False.elim (litNe 1 5 (by decide) nt)
    · rw [ite_eq_right h3] at nt
      by_cases h4:F (G A)=lit 4
      · exact h4
      · rw [ite_eq_right h4] at nt
        by_cases h5:F (G A)=lit 5
        · rw [ite_eq_left h5] at nt
          by_cases z:F A=Z
          · rw [z,condZ] at nt;exact False.elim (litNe 3 5 (by decide) nt)
          · rw [condNZ z] at nt;exact False.elim (litNe 4 5 (by decide) nt)
        · rw [ite_eq_right h5] at nt
          exact False.elim (Equations.nz _ nt.symm)
  refine ⟨G (G A),?_⟩
  rw [t] at aeq
  rcases (signedValidExact A).mp h with ⟨z|o,_⟩|r|r
  · left;exact e.symm.trans (congrArg₂ pairN z aeq.symm)
  · right;exact e.symm.trans (congrArg₂ pairN o aeq.symm)
  · exact False.elim ((viewNotResource A i (by rw [nt];exact litNe 5 0 (by decide))).2 r)
  · exact False.elim ((viewNotResource A i (by rw [nt];exact litNe 5 0 (by decide))).1 r)

#print axioms viewTagInvariant
#print axioms viewTagNegation
end PALogic.Spec.PA.Signed.Preproof

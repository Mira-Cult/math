import FiniteOrderCollapsing.PRA.LazyPRASemanticMarker
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1000000
namespace FiniteTrace.LazyNumeric
open Aperture.Bridge Aperture.Code Aperture.PRA Aperture.PRA.Packed Aperture.PRA.Packed.Rows
attribute [local instance] Classical.propDecidable
noncomputable section
variable {M : Type} [Ops M] [Model M]

def semGoodM (m s : M) := goodShadowM s ∧ semShadowM m s=O
def semOptM (m s : M) := s=Z ∨ semGoodM m (P s)

theorem semShadowStepM (m n s : M) (h : semGoodM m s) :
    semOptM m (shadowStepM n s) := by
  have hg := geoShapeStep n s h.1
  have hs : semStepOK m (shadowStepM n s) := by
    cases geoShadowInv s h.1.1 with
    | eval e env p post k hk hp =>
      exact semEvalStepM m n e env p post k ((semEvalStateE _ _ _ _ _ _).mp h.2)
    | call f x p r post k hk hp =>
      have hf := ((shapeShadowCall _ _ _ _ _ _).mp h.1.2).1
      exact semCallStepM m n f x p r post k hf ((semCallStateE _ _ _ _ _ _ _).mp h.2)
    | ret a k hk => exact semRetStepM m n a k hk ((semRetStateE _ _ _).mp h.2)
  by_cases hz : shadowStepM n s=Z
  · exact Or.inl hz
  · exact Or.inr ⟨(hg.resolve_left hz).1,hs.resolve_left hz⟩

theorem semMarkerModel (m s : M) (h : semGoodM m s) : legalMarkM m s=O := by
  cases geoShadowInv s h.1.1 with
  | eval e env p post k hk hp =>
    exact evalLegalM m e env p post k ((semEvalStateE _ _ _ _ _ _).mp h.2)
  | call f x p r post k hk hp =>
    have hf := ((shapeShadowCall _ _ _ _ _ _).mp h.1.2).1
    exact callLegalM m f x p r post k hf ((semCallStateE _ _ _ _ _ _ _).mp h.2)
  | ret a k hk => exact retLegalM m a k hk ((semRetStateE _ _ _).mp h.2)

theorem initialSemM (m : M) (h : at1 closedSourcePR m=O) : semGoodM m (P (initialM m)) := by
  refine ⟨initialGeo m,?_⟩
  obtain ⟨he,hw⟩ := closedGuardM m h
  rw [initialModelE,predS]
  apply (semEvalStateE _ _ _ _ _ _).mpr
  unfold semEvalStateM
  rw [majorNode4,semKDoneM,predS,backChainNil]
  exact ⟨rootChildOneM m,semNil,he,by rw [hw];exact leZ _,Equations.nz _,rfl⟩

theorem semRepliesM (m s : M) (h : semOptM m (G s)) : semOptM m (G (at1 repliesStepPR s)) := by
  rw [repliesStepE]
  split
  · exact h
  · rw [sndPair]
    split
    · exact Or.inl rfl
    · rename_i hn
      exact semShadowStepM m (head (F s)) (P (G s)) (h.resolve_left hn)

theorem replyPrefixSemM (m rs : M) (h : at1 closedSourcePR m=O) : semOptM m (replyPrefixM m rs) := by
  rw [replyPrefixE]
  refine Model.induction (fun i => semOptM m (G (run repliesStepPR i (pairN rs (initialM m)))))
    (by unfold semOptM semGoodM goodShadowM geoShadowM shapeShadowM semShadowM initialM;pra_matrix) ?_ ?_ rs
  · rw [runZ,sndPair];exact Or.inr (initialSemM m h)
  · intro i ih;rw [runS];exact semRepliesM _ _ ih

theorem legalityMonitorE (m rs : M) :
    at2 legalityMonitorPR m rs=if replyPrefixM m rs=Z then O else legalMarkM m (P (replyPrefixM m rs)) := by
  unfold at2 legalityMonitorPR
  simp only [chooseE,condIf,twoE,oneE,predE,numPRE,Equations.proj,push,Fin.cases_zero,show (1:Fin 2)=Fin.succ 0 by rfl,Fin.cases_succ]
  rfl

theorem legalityMonitorModel (m rs : M) (h : at1 closedSourcePR m=O) : at2 legalityMonitorPR m rs=O := by
  rw [legalityMonitorE]
  split
  · rfl
  · rename_i hn
    exact semMarkerModel m (P (replyPrefixM m rs)) ((replyPrefixSemM m rs h).resolve_left hn)

open Aperture.PRA.Object

def closedLegalityMatrix : Fm :=
  .imp (.eq (Tm.one closedSourcePR (.var 0)) (.succ .zero))
    (.eq (Tm.two legalityMonitorPR (.var 0) (.var 1)) (.succ .zero))

/-- Object-PRA, not a host theorem about standard natural numbers.
The source guard and numerical marker acceptance are the original
published programs, with no extra semantic closure or consistency axiom. -/
theorem literalClosedLegalityDerives : Derives plain [] closedLegalityMatrix := by
  apply complete
  intro M _ _ _ ν _
  simp only [closedLegalityMatrix,Fm.holds,Tm.valOne,Tm.valTwo,Tm.valSucc,Tm.valZero,Tm.val]
  exact legalityMonitorModel (ν 0) (ν 1)

#print axioms semShadowStepM
#print axioms semMarkerModel
#print axioms initialSemM
#print axioms replyPrefixSemM
#print axioms legalityMonitorModel
#print axioms literalClosedLegalityDerives
end
end FiniteTrace.LazyNumeric


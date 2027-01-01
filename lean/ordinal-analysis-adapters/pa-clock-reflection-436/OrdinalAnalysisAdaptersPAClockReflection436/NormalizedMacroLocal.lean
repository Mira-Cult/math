import OrdinalAnalysisAdaptersPAClockReflection436.NormalizedMacroValidity
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 18000000
set_option linter.unusedSimpArgs false
namespace PALogic.Spec.PA.Signed.NormalizedMacro
open Aperture.Bridge Aperture.Code Aperture.PRA Aperture.PRA.Packed
open PALogic.Spec.PA.Signed PALogic.Spec.PA.Signed.Identity
open PALogic.Spec.PA.Signed.Preproof
open PALogic.Spec.PA.Signed.MacroPrefix
open PALogic.Spec.PA.Signed.MacroPrefix.RawFamily
open BeeperPA.Ordinal.Coding.Model
open scoped Aperture.PRA.Packed
variable {M:Type} [Ops M] [Model M]
attribute [local instance] Classical.propDecidable

theorem unaryRoster (b r w:M):unaryIntro b (appendM r w) (appendM r (consN b w)):=by
  intro a h
  rw [memberAppend,memberCons] at h
  rw [memberCons,memberAppend]
  rcases h with hr|he|hw
  · exact .inr (.inl hr)
  · exact .inl he
  · exact .inr (.inr hw)

theorem universalRoster (b i r w:M):pairIntro b (RawFamily.absent i) (appendM r w) (appendM (consN (RawFamily.absent i) r) (consN b w)):=by
  intro a h
  simp only [memberAppend,memberCons] at h ⊢
  rcases h with (he|hr)|(he|hw)
  · exact .inr (.inl he)
  · exact .inr (.inr (.inl hr))
  · exact .inl he
  · exact .inr (.inr (.inr hw))

theorem pendingRoster (a b r w:M):unaryIntro b (consN a (appendM r w)) (appendM r (consN a (consN b w))):=by
  intro x h
  simp only [memberAppend,memberCons] at h ⊢
  rcases h with hr|he|he|hw
  · exact .inr (.inr (.inl hr))
  · exact .inr (.inl he)
  · exact .inl he
  · exact .inr (.inr (.inr hw))

theorem resourceRoster (n r w:M)(h:member (RawFamily.absent n) r):
    unaryIntro (pairN (lit 2) n) (appendM r w) (consN (pairN (lit 2) n) (consN (RawFamily.absent n) Z)):=by
  intro a ha
  rw [memberCons,memberCons] at ha
  rcases ha with e|e|e
  · rw [←e];exact memberHead _ _
  · rw [←e];exact memberTail _ _ _ ((memberAppend _ _ _).mpr (.inl h))
  · exact False.elim (memberZero _ e)

/-- Exact branch word of a raw single-premise operation. -/
theorem expandSingle (a n i w:M)(h:F (macroRuleViewM a n i)≠lit 8):
    macroExpandM a n i w=consN (G (G (G (macroRuleViewM a n i)))) w:=by
  have ne:F (PALogic.Spec.PA.Signed.principalM a n)≠lit 2:=by intro e;apply h;rw [RawFamily.viewTag,e,ite_eq_left rfl]
  rw [viewBranch]
  unfold macroExpandM;dsimp only;rw [ite_eq_right ne]

theorem expandDouble (a n i w:M)(eq:F (PALogic.Spec.PA.Signed.principalM a n)=lit 2):
    macroExpandM a n i w=consN (G (G (G (macroRuleViewM a n i)))) (consN (G (G (PALogic.Spec.PA.Signed.principalM a n))) w):=by
  rw [viewBranch,eq,ite_eq_right (show (lit 2:M)≠O from litNe 2 1 (by decide))]
  unfold macroExpandM;dsimp only;rw [eq,ite_eq_left rfl]

/-- The actual signed principal evaluator has no tag8 branch; tag8
is introduced solely by the new macro wrapper around tag2. -/
theorem principalNotEight (a n:M):F (PALogic.Spec.PA.Signed.principalM a n)≠lit 8:=by
  unfold PALogic.Spec.PA.Signed.principalM PALogic.Spec.PA.Signed.principalPR at2
  let v:=push a (push n Fin.elim0)
  change F (eval _ v)≠lit 8
  have sg:eval (one first (.proj 0)) v=F a:=by rw [oneE,Equations.proj,fE];rfl
  have tw:eval (constant 2) v=lit 2:=constE _ _
  by_cases h:F a<ₚlit 2
  · rw [ltIfYes _ _ _ _ v (by rw [sg,tw];exact h)]
    simp only [eqIfE',chooseE,oneE,constE,pairE,principalNode,Equations.proj,fE,gE,Equations.zero]
    change F (if F (G a)=lit 3 then cond (F a) (pairN (lit 2) _) (pairN (lit 1) _)
      else if F (G a)=lit 4 then pairN (lit 5) _ else if F (G a)=lit 5 then cond (F a) (pairN (lit 3) _) (pairN (lit 4) _) else Z)≠_
    by_cases t3:F (G a)=lit 3
    · rw [ite_eq_left t3]
      by_cases z:F a=Z
      · rw [z,condZ,fstPair];exact litNe 2 8 (by decide)
      · rw [condNZ z,fstPair];exact litNe 1 8 (by decide)
    · rw [ite_eq_right t3]
      by_cases t4:F (G a)=lit 4
      · rw [ite_eq_left t4,fstPair];exact litNe 5 8 (by decide)
      · rw [ite_eq_right t4]
        by_cases t5:F (G a)=lit 5
        · rw [ite_eq_left t5]
          by_cases z:F a=Z
          · rw [z,condZ,fstPair];exact litNe 3 8 (by decide)
          · rw [condNZ z,fstPair];exact litNe 4 8 (by decide)
        · rw [ite_eq_right t5,fstZ];exact litNe 0 8 (by decide)
  · rw [ltIfNo _ _ _ _ v (by rw [sg,tw];exact (leOrLt _ _).resolve_right h),Equations.zero,fstZ]
    exact litNe 0 8 (by decide)

theorem doubleTag (f:RawFamily)(L:Law f M)(p i:M)(hp:f.valid p)(h:f.tagM p i=lit 8):
    F (PALogic.Spec.PA.Signed.principalM (f.principalM p) (f.witnessM p i))=lit 2:=by
  have rr: f.ruleM p i=macroRuleViewM (f.principalM p) (f.witnessM p i) i:=(L.localRule p i hp).2.1
  change F (f.ruleM p i)=lit 8 at h
  rw [rr,RawFamily.viewTag] at h
  by_contra ne
  rw [ite_eq_right ne] at h
  exact principalNotEight _ _ h
end PALogic.Spec.PA.Signed.NormalizedMacro

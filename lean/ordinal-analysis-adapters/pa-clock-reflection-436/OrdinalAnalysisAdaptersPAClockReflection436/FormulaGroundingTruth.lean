import OrdinalAnalysisAdaptersPAClockReflection436.TermGroundingTruth
import OrdinalAnalysisAdaptersPAClockReflection436.ArithmeticAcceptedTruth
import OrdinalAnalysisAdaptersPAModel436.SourceGroundingLaws
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 8000000
namespace PALogic.Spec.PA.Signed.Arithmetic
open Aperture.PRA Aperture.PRA.Packed Aperture.PRA.Packed.Rows Aperture.Bridge Aperture.Code
open PALogic.Spec.PA.Certificate.NumericalCheck.Model PALogic.Spec.PA.NumericSyntax PALogic.Spec.PA.NumericSyntax.Model
open scoped Aperture.PRA.Packed
attribute [local instance] Classical.propDecidable
variable {M:Type} [Ops M] [Model M]
attribute [local irreducible] qfTruthPR formHeightPR formSubPR termHeightPR termSubPR numeralRaw wordGetDPR
private theorem litNe (n m:Nat)(h:n≠m):(lit n:M)≠lit m:=fun z=>h (litInjective n m z)
private theorem qfAll (x a e:M):qfTruth (allN x a) e=Z:=qfOther (lit 5) _ _ (litNe 5 0 (by decide)) (litNe 5 1 (by decide)) (litNe 5 3 (by decide)) (litNe 5 4 (by decide))

theorem qfGroundStep (x e:M): ∀ n:M,at1 formHeightPR n≠Z→
    qfTruth (groundSub x (at2 wordGetDPR x e) n) e=qfTruth n e:=by
  refine strongQF (fun n:M=>at1 formHeightPR n≠Z→qfTruth (groundSub x (at2 wordGetDPR x e) n) e=qfTruth n e) (by unfold qfTruth;pra_matrix) ?_
  intro n ih hv
  let k:=F n
  let a:=G n
  let d:=F a
  let c:=G a
  have hp:pairN k a=n:=decodePair _
  have hd:pairN d c=a:=decodePair _
  by_cases h0:k=Z
  · rw [←hp,h0,←hd] at hv ⊢
    change at1 formHeightPR (pairN (lit 0) (pairN d c))≠Z at hv
    rw [formAtom _ _ 0 (.inl rfl)] at hv
    obtain ⟨hvb,hvc⟩:=(bPos _ _).mp hv
    unfold groundSub
    change qfTruth (at2 formSubPR (pairN (lit 0) (pairN d c)) _) e=qfTruth (eqN d c) e
    rw [subAtom 0 _ _ _ (.inl rfl)]
    change qfTruth (eqN (at2 termSubPR d _) (at2 termSubPR c _)) e=qfTruth (eqN d c) e
    rw [qfEqN,qfEqN,termEvalGroundStep x e d hvb,termEvalGroundStep x e c hvc]
  by_cases h1:k=lit 1
  · rw [←hp,h1,←hd,formAtom _ _ 1 (.inr rfl)] at hv
    obtain ⟨hvb,hvc⟩:=(bPos _ _).mp hv
    rw [←hp,h1,←hd]
    unfold groundSub
    rw [subAtom 1 _ _ _ (.inr rfl)]
    change qfTruth (ltN (at2 termSubPR d _) (at2 termSubPR c _)) e=qfTruth (ltN d c) e
    rw [qfLtN,qfLtN,termEvalGroundStep x e d hvb,termEvalGroundStep x e c hvc]
  by_cases h3:k=lit 3
  · have hb:d<ₚn:=by rw [←hp,←hd];exact leTrans (leSucc (fstSmall _ _)) (rightStrict _ _ h0)
    have hc:c<ₚn:=by rw [←hp,←hd];exact leTrans (leSucc (sndSmall _ _)) (rightStrict _ _ h0)
    rw [←hp,h3,←hd,formImp] at hv
    obtain ⟨hvb,hvc⟩:=(bPos _ _).mp hv
    rw [←hp,h3,←hd]
    unfold groundSub
    rw [subImp,qfImp,qfImp]
    change (if qfTruth (groundSub x (at2 wordGetDPR x e) d) e=Z then Z else if qfTruth (groundSub x (at2 wordGetDPR x e) c) e=Z then Z else if qfTruth (groundSub x (at2 wordGetDPR x e) d) e=lit 2 then O else qfTruth (groundSub x (at2 wordGetDPR x e) c) e)=_
    rw [ih d hb hvb,ih c hc hvc]
  by_cases h4:k=lit 4
  · have ha:a<ₚn:=by rw [←hp];exact rightStrict _ _ h0
    rw [←hp,h4,formNeg] at hv
    rw [←hp,h4];unfold groundSub
    rw [subNeg,qfNeg,qfNeg]
    change (if qfTruth (groundSub x (at2 wordGetDPR x e) a) e=O then lit 2 else if qfTruth (groundSub x (at2 wordGetDPR x e) a) e=lit 2 then O else Z)=_
    rw [ih a ha ((uPos _).mp hv)]
  by_cases h5:k=lit 5
  · rw [←hp,h5,←hd];unfold groundSub;rw [subAll]
    split <;> simp only [qfOther (lit 5) _ _ (litNe 5 0 (by decide)) (litNe 5 1 (by decide)) (litNe 5 3 (by decide)) (litNe 5 4 (by decide))]
  exact False.elim (hv (hp ▸ formOther k a h0 h1 h3 h4 h5))

theorem qfGroundRange (a e:M)(ha:at1 formHeightPR a≠Z):∀ k:M,
    qfTruth (groundRange k a e) e=qfTruth a e:=by
  apply Aperture.PRA.Model.induction (fun k:M=>qfTruth (groundRange k a e) e=qfTruth a e) (by unfold qfTruth;pra_matrix)
  · rw [groundRangeZero]
  · intro k ih;rw [groundRangeSucc,qfGroundStep _ _ _ (groundRangeValid a e ha k),ih]

theorem qfGroundTruth (a e:M)(ha:at1 formHeightPR a≠Z):qfTruth (ground a e) e=qfTruth a e:=qfGroundRange a e ha _
theorem acceptedGroundedArithmeticTruth (d f e:M)(h:VProof d f)
    (tag:F (G d)=lit 8∨F (G d)=lit 10∨F (G d)=lit 11∨F (G d)=lit 12∨F (G d)=lit 13∨F (G d)=lit 14∨F (G d)=lit 15∨F (G d)=lit 16∨F (G d)=lit 17):
    qfTruth (ground (G f) e) e=O:=by
  rw [qfGroundTruth _ _ ((vFormIff _).mp (proofRead h).2.2).2]
  exact acceptedArithmeticTruth d f e h tag

#print axioms acceptedGroundedArithmeticTruth
#print axioms qfGroundStep
#print axioms qfGroundTruth
end PALogic.Spec.PA.Signed.Arithmetic

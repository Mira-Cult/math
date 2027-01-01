import OrdinalAnalysisAdaptersPAClockReflection436.GraphFalseReady
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 5000000
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
namespace PALogic.Spec.PA.Signed.FalsePlan
open PALogic.Spec.PA
open PALogic.Spec.PA.Signed.Preproof (power3 power3Zero power3Succ power3Growth power3Mono)
open Aperture.Bridge Aperture.Code Aperture.PRA Aperture.PRA.Packed
open L2Logic.CodedOmega.Literal.L2Transfer.ArithLaws
open scoped Aperture.PRA.Packed
variable {M:Type} [Ops M] [Model M]

private theorem numeralLeAux (a b:Nat)(h:a≤b):(lit a:M)≤ₚlit b:=by
  induction h with
  |refl=>exact leR _
  |step _ ih=>exact leTrans ih (leStep _)

private theorem pow4 :power3 (lit 4:M)=lit 81:=by
  change power3 (S (S (S (S Z))))=_
  repeat rw [power3Succ]
  rw [power3Zero]
  simp only [O,addS,addZ]
  try rfl

theorem coefficient12 (a:M)(h:lit 4≤ₚa):timesM (lit 12) a≤ₚpower3 a :=by
  have hh:∀n:M,timesM (lit 12) (lit 4⊕ₚn)≤ₚpower3 (lit 4⊕ₚn):=by
    apply Model.induction (fun n:M=>timesM (lit 12) (lit 4⊕ₚn)≤ₚpower3 (lit 4⊕ₚn)) (by unfold timesM power3 LEq;pra_matrix)
    · rw [addZ]
      have h1:timesM (lit 12:M) (lit 4)=lit 48:=by
        change timesM (lit 12:M) (S (S (S (S Z))))=_
        repeat rw [timesMSuccRight]
        rw [timesMZeroRight]
        simp only [lit,addS,addZ]
      have h2:=pow4 (M:=M)
      rw [h1,h2]
      exact numeralLeAux _ _ (by decide)
    · intro n ih
      rw [addS,timesMSuccRight,power3Succ]
      let x:=lit 4⊕ₚn
      have hx:(lit 12:M)≤ₚpower3 x:=by
        have q:lit 4≤ₚx:=leParts _ _
        exact leTrans (by rw [pow4];exact numeralLeAux _ _ (by decide)) (power3Mono _ _ q)
      exact leTrans (leTrans (leAddRight ih _) (leAddLeft _ hx)) (leParts _ _)
  have e:=invSub _ _ h
  exact e ▸ hh (a⊖ₚlit 4)

theorem coefficientReserve (i d B c:M)(hi:i≤ₚd)(hB:lit 4≤ₚB)
    (ready:power3 (S (d⊕ₚB))≤ₚc):
    timesM (lit 12) (S (i⊕ₚB))≤ₚc :=by
  have h:lit 4≤ₚS (d⊕ₚB):=leTrans hB (leTrans (leParts' _ _) (leStep _))
  have le:S (i⊕ₚB)≤ₚS (d⊕ₚB):=leSucc (leAddRight hi _)
  exact leTrans (by rw [mulMComm, mulMComm (lit 12)];exact mulMLe _ _ _ le)
    (leTrans (coefficient12 _ h) ready)
theorem rowChoiceCoefficient (r:Row)(e k B c:M)(h:Controlled r.plan)(bad:Bad r.plan e)
    (kind:r.plan.kind=3)(env:EnvBound e k)(weight:lit (formWeight r.form)≤ₚB)
    (hB:lit 4≤ₚB)(ready:markerReserve B k≤ₚc):
    timesM (lit 12) (S (at1 r.plan.choosePR e⊕ₚB))≤ₚc:=by
  rcases r with ⟨j,s,p,P⟩
  cases P <;> try (simp [Plan.kind] at kind)
  case allPos x p v Q =>
    obtain ⟨t,ht,hv⟩:=h.2
    have hweight:=leTrans (numeralLeAux _ _ ht) weight
    have d:val t e≤ₚpower3 (timesM B (S k)):=leTrans
      (termPowerBound t e k (fun j _=>envBoundVal e k env j))
      (power3Mono _ _ (mulMLe _ _ _ hweight))
    exact coefficientReserve _ _ _ _ (leTrans (leStep _) (leTrans (hv M e bad) d)) hB ready

theorem markChoiceCoefficient {s:Bool}{p:Form}(P:Plan s p)(off:Nat)(h:Controlled P)
    (m k B c:M)(guard:at1 (markGuardPR (rows P off)) m=O)
    (kind:at1 (markKindPR (rows P off)) m=lit 3)
    (env:EnvBound (G m) k)(weight:lit (formWeight p)≤ₚB)(hB:lit 4≤ₚB)
    (ready:markerReserve B k≤ₚc):
    timesM (lit 12) (S (at1 (markChoicePR (rows P off)) m⊕ₚB))≤ₚc:=by
  let rs:=rows P off
  have nd:(rs.map Row.label).Nodup:=by unfold rs;rw [rowLabels];exact List.nodup_range'
  obtain ⟨r,hr,eq,bad⟩:=markAdmitted rs m guard
  have ck:at1 (markKindPR rs) m=lit r.plan.kind:=by conv_lhs => rw [eq];rw [markKindAt _ nd _ hr]
  have cv:at1 (markChoicePR rs) m=at1 r.plan.choosePR (G m):=by conv_lhs => rw [eq];rw [markChoiceAt _ nd _ hr]
  have hc:=allControlled P off h r hr
  have ki:r.plan.kind=3:=litInjective _ _ (ck.symm.trans kind)
  change timesM (lit 12) (S (at1 (markChoicePR rs) m⊕ₚB))≤ₚc
  rw [cv]
  exact rowChoiceCoefficient _ _ _ _ _ hc.1 bad ki env (leTrans (numeralLeAux _ _ hc.2) weight) hB ready
#print axioms markChoiceCoefficient
#print axioms coefficient12
#print axioms coefficientReserve
end PALogic.Spec.PA.Signed.FalsePlan

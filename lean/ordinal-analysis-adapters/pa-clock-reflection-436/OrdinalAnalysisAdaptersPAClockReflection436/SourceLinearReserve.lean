import OrdinalAnalysisAdaptersPAClockReflection436.GoalMarkerPayment
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 5000000
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
namespace PALogic.Spec.PA.Signed.FalsePlan
open PALogic.Spec.PA.Signed.Preproof (power3 power3Zero power3Succ power3Mono)
open Aperture.Bridge Aperture.Code Aperture.PRA Aperture.PRA.Packed
open L2Logic.CodedOmega.Literal.L2Transfer.ArithLaws
open scoped Aperture.PRA.Packed
variable {M:Type} [Ops M] [Model M]

/-- A reusable linear lower estimate for the actual numerical power3
budget, with an explicit finite-base proof. -/
theorem linearPower (a b n:M)(h0:timesM a b≤ₚpower3 b)(h1:a≤ₚpower3 b)(hn:b≤ₚn):
    timesM a n≤ₚpower3 n:=by
  have hs:∀k:M,timesM a (b⊕ₚk)≤ₚpower3 (b⊕ₚk):=by
    apply Model.induction (fun k:M=>timesM a (b⊕ₚk)≤ₚpower3 (b⊕ₚk)) (by unfold timesM power3 LEq;pra_matrix)
    · rw [addZ];exact h0
    · intro k ih
      rw [addS,timesMSuccRight,power3Succ]
      have ha:a≤ₚpower3 (b⊕ₚk):=leTrans h1 (power3Mono _ _ (leParts _ _))
      exact leTrans (leTrans (leAddRight ih _) (leAddLeft _ ha)) (leParts _ _)
  exact invSub _ _ hn ▸ hs (n⊖ₚb)
private theorem numeralLe (a b:Nat)(h:a≤b):(lit a:M)≤ₚlit b:=by
  induction h with
  |refl=>exact leR _
  |step _ ih=>exact leTrans ih (leStep _)
private theorem pow4 :power3 (lit 4:M)=lit 81:=by
  change power3 (S (S (S (S Z))))=_
  repeat rw [power3Succ]
  rw [power3Zero]
  simp only [O,addS,addZ]
  try rfl
theorem coefficient18 (a:M)(h:lit 4≤ₚa):timesM (lit 18) a≤ₚpower3 a:=by
  apply linearPower (lit 18) (lit 4) a _ _ h
  · have eq:timesM (lit 18:M) (lit 4)=lit 72:=by
      change timesM (lit 18:M) (S (S (S (S Z))))=_
      repeat rw [timesMSuccRight]
      rw [timesMZeroRight]
      simp only [lit,addS,addZ]
    rw [eq,pow4];exact numeralLe _ _ (by decide)
  · rw [pow4];exact numeralLe _ _ (by decide)

/-- Exact finite induction source count bound, in any PRA model.
If m bounds the old cap and the selected induction numeral and the
cap bounds the original source-code size D, the uniform receipt base
power3(m+1) pays the full 3*(4+2*(D+1)+4*i) rank-tail debt. -/
theorem inductionLinearReserve (D i m:M)(hd:D≤ₚm)(hi:i≤ₚm)(hm:lit 4≤ₚm):
    timesM (lit 3) ((lit 4⊕ₚtimesM (lit 2) (S D))⊕ₚtimesM (lit 4) i)≤ₚpower3 (S m):=by
  have h2:timesM (lit 2) (S D)≤ₚtimesM (lit 2) (S m):=by
    rw [mulMComm,mulMComm (lit 2) (S m)];exact mulMLe _ _ _ (leSucc hd)
  have h4:timesM (lit 4) i≤ₚtimesM (lit 4) m:=by
    rw [mulMComm,mulMComm (lit 4) m];exact mulMLe _ _ _ hi
  have h:((lit 4⊕ₚtimesM (lit 2) (S D))⊕ₚtimesM (lit 4) i)≤ₚ
      ((lit 4⊕ₚtimesM (lit 2) (S m))⊕ₚtimesM (lit 4) m):=
    leTrans (leAddRight (leAddLeft _ h2) _) (leAddLeft _ h4)
  have eq:((lit 4⊕ₚtimesM (lit 2) (S m))⊕ₚtimesM (lit 4) m)=timesM (lit 6) (S m):=by
    rw [timesMSuccRight,timesMSuccRight]
    have e:timesM (lit 6:M) m=timesM (lit 2) m⊕ₚtimesM (lit 4) m:=by
      have c:(lit 2:M)⊕ₚlit 4=lit 6:=by simp [lit,addS,addZ]
      rw [←c]
      exact mulMAddLeft _ _ _
    rw [e]
    -- Both finite constants normalize to six; addition is associative/commutative.
    have c:(lit 4:M)⊕ₚlit 2=lit 6:=by simp [lit,addS,addZ]
    rw [←c]
    let x:=timesM (lit 2) m
    let y:=timesM (lit 4) m
    change ((lit 4⊕ₚ(x⊕ₚlit 2))⊕ₚy)=(x⊕ₚy)⊕ₚ(lit 4⊕ₚlit 2)
    calc
      _ = ((lit 4⊕ₚx)⊕ₚlit 2)⊕ₚy := by rw [addAssoc (lit 4) x (lit 2)]
      _ = ((x⊕ₚlit 4)⊕ₚlit 2)⊕ₚy := by rw [addComm (lit 4) x]
      _ = (x⊕ₚ(lit 4⊕ₚlit 2))⊕ₚy := by rw [addAssoc x (lit 4) (lit 2)]
      _ = x⊕ₚ((lit 4⊕ₚlit 2)⊕ₚy) := by rw [addAssoc]
      _ = x⊕ₚ(y⊕ₚ(lit 4⊕ₚlit 2)) := by rw [addComm (lit 4⊕ₚlit 2) y]
      _ = (x⊕ₚy)⊕ₚ(lit 4⊕ₚlit 2) := by rw [addAssoc]
  have p:timesM (lit 3) (timesM (lit 6) (S m))=timesM (lit 18) (S m):=by
    rw [←mulMAssoc]
    have e:timesM (lit 3:M) (lit 6)=lit 18:=by
      change timesM (lit 3:M) (S (S (S (S (S (S Z))))))=_
      repeat rw [timesMSuccRight]
      rw [timesMZeroRight]
      simp only [lit,addS,addZ]
    rw [e]
  have delta:timesM (lit 3) ((lit 4⊕ₚtimesM (lit 2) (S D))⊕ₚtimesM (lit 4) i)≤ₚ
    timesM (lit 3) (((lit 4⊕ₚtimesM (lit 2) (S m))⊕ₚtimesM (lit 4) m)):=by
      rw [mulMComm,mulMComm (lit 3) (((lit 4⊕ₚtimesM (lit 2) (S m))⊕ₚtimesM (lit 4) m))]
      exact mulMLe _ _ _ h
  rw [eq,p] at delta
  exact leTrans delta (coefficient18 _ (leTrans hm (leStep _)))

#print axioms linearPower
#print axioms inductionLinearReserve
end PALogic.Spec.PA.Signed.FalsePlan

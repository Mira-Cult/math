import OrdinalAnalysisAdaptersPAClockReflection436.NormalizedIdentityRank
import OrdinalAnalysisAdaptersPAClockReflection436.ProperCoreReduceAcc
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 5000000
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
namespace PALogic.Spec.PA.Signed.Preproof.SmallPadding
open Aperture.Bridge Aperture.Code Aperture.PRA Aperture.PRA.Packed
open Aperture.PRA.LiteralDiagonal.Model Aperture.PRA.LiteralDiagonal.StepDown
open Aperture.PRA.LiteralDiagonal.StepDown.SmallRank
open PALogic.Spec.PA.Signed PALogic.Spec.PA.Signed.Preproof
open BeeperPA.Ordinal.Coding.Model OrdinalProperties.Goodstein.Model
open scoped Aperture.PRA.Packed
attribute [local instance] Classical.propDecidable
variable {M:Type}[Ops M][Model M]
local notation "oneOrd"=>consN (Z:M) Z

/-- Actual Acc with index zero: when the child already has the common
sibling ordinal it is returned unchanged. Otherwise the original
StepDown program pays the jump and Acc neither adds nor removes a
resource literal. The caller supplies the actual retained resource
bound; no synthetic marker is introduced. -/
def pad {k:Nat}(p m n u v:PR k):PR k:=
  let receipt:=NormalizedIdentity.at4Expr SmallRank.receiptPR m n u v
  let acc:=three accNodePR .zero receipt p
  eqIf m u (eqIf n v p acc) acc
def padPR:PR 5:=pad (.proj 0) (.proj 1) (.proj 2) (.proj 3) (.proj 4)
def padM (p m n u v:M):M:=eval padPR (push p (push m (push n (push u (push v Fin.elim0)))))
theorem padRead {k:Nat}(p m n u v:PR k)(xs:Fin k→M):
    eval (pad p m n u v) xs=padM (eval p xs) (eval m xs) (eval n xs) (eval u xs) (eval v xs) := by
  unfold padM padPR
  simp only [pad,eqIfE',NormalizedIdentity.at4ExprExact,Aperture.PRA.Packed.Parametric.threeEActual,Equations.zero,Equations.proj]
  rfl

theorem padExact (p m n u v:M):padM p m n u v=
    if m=u then if n=v then p else actualAcc Z (SmallRank.receipt m n u v) p
    else actualAcc Z (SmallRank.receipt m n u v) p:=by
  unfold padM padPR
  simp only [pad,eqIfE',NormalizedIdentity.at4ExprExact,Aperture.PRA.Packed.Parametric.threeEActual,Equations.zero,Equations.proj]
  rfl

theorem accEndZero (w:M):accEnd Z w=w:=by
  unfold accEnd
  rw [ite_eq_left rfl]

theorem padProper (leaf:PR 1)(p m n u v:M)(h:properCore leaf p)
    (ord:ordM p=rank u v)
    (le:u<ₚm∨u=m∧v≤ₚn)
    (bound:u<ₚm→v≤ₚguardBase (endM p) (accM p)):
    let q:=padM p m n u v
    properCore leaf q∧ordM q=rank m n∧endM q=endM p∧cutM q=cutM p∧accM q=accM p := by
  dsimp only
  rw [padExact]
  have paid (strict:u<ₚm∨u=m∧v<ₚn):
      let s:=SmallRank.receipt m n u v
      properCore leaf (actualAcc Z s p)∧ordM (actualAcc Z s p)=rank m n∧
        endM (actualAcc Z s p)=endM p∧cutM (actualAcc Z s p)=cutM p∧accM (actualAcc Z s p)=accM p := by
    dsimp only
    have r:=receiptInfo m n u v (guardBase (endM p) (accM p)) strict bound
    rw [←rankFiniteSucc,←ord] at r
    have fields:=actualAccFields (Z:M) (SmallRank.receipt m n u v) p
    rw [accEndZero] at fields
    refine ⟨properAccIntro leaf Z _ p _ h (by rw [accEndZero];exact r),fields.2.1.trans r.2.1,fields.1,fields.2.2.1,fields.2.2.2⟩
  by_cases eq:m=u
  · rw [ite_eq_left eq]
    by_cases e:n=v
    · rw [ite_eq_left e,eq,e];exact ⟨h,ord,rfl,rfl,rfl⟩
    · rw [ite_eq_right e]
      have vl:v≤ₚn:=(le.resolve_left (fun h=>notLT _ (eq ▸ h))).2
      have vl':v<ₚn:=(ltOrEq vl).resolve_right (fun h=>e h.symm)
      exact paid (.inr ⟨eq.symm,vl'⟩)
  · rw [ite_eq_right eq]
    exact paid (.inl (le.resolve_right (fun h=>eq h.1.symm)))

#print axioms padProper
end PALogic.Spec.PA.Signed.Preproof.SmallPadding

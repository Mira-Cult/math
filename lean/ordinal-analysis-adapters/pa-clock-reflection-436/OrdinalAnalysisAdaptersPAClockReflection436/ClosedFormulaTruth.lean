import OrdinalAnalysisAdaptersPAClockReflection436.ClosedTermValue
import OrdinalAnalysisAdaptersPAClockReflection436.FormulaGroundingTruth
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 16000000
set_option linter.unusedSimpArgs false
namespace PALogic.Spec.PA.NumericSyntax.Model
open Aperture.Bridge Aperture.Code Aperture.PRA Aperture.PRA.Packed
open PALogic.Spec.PA.NumericSyntax PALogic.Spec.PA.Certificate.NumericalCheck
open scoped Aperture.PRA.Packed
variable {M:Type} [Ops M] [Model M]
attribute [local instance] Classical.propDecidable
attribute [local irreducible] formHeightPR freePR termHeightPR varPR
/-- General literal bounded absence scan for any supplied numerical
occurrence checker. This handles actual free-variable checks without
assuming the external universal property inside QF induction. -/
def absenceLoop (occ:PR 2):PR 2:=.recN (constant 1)
  (chooseZero (.proj 0) .zero (chooseZero (two occ (.proj 2) (.proj 1)) (constant 1) .zero))
def absenceScan (occ:PR 2):PR 1:=two (absenceLoop occ) (inc (.proj 0)) (.proj 0)
theorem absenceStep (occ:PR 2)(n t:M):at2 (absenceLoop occ) (S n) t=cond (at2 (absenceLoop occ) n t) Z (cond (at2 occ t n) O Z):=by
  unfold at2 absenceLoop;rw [Equations.recS];simp only [chooseE,Equations.proj,Equations.zero,twoE,constE];rfl
theorem absenceBit (occ:PR 2)(t:M):∀n:M,at2 (absenceLoop occ) n t=Z∨at2 (absenceLoop occ) n t=O:=by
  apply Model.induction (fun n=>at2 (absenceLoop occ) n t=Z∨at2 (absenceLoop occ) n t=O) (by pra_matrix)
  · right;unfold at2 absenceLoop;rw [Equations.recZ,constE];rfl
  · intro n _;rw [absenceStep];by_cases h:at2 (absenceLoop occ) n t=Z
    · rw [h,condZ];exact .inl rfl
    · rw [condNZ h];by_cases h':at2 occ t n=Z
      · rw [h',condZ];exact .inr rfl
      · rw [condNZ h'];exact .inl rfl
theorem absenceRead (occ:PR 2)(n t i:M)(h:at2 (absenceLoop occ) n t=O)(hi:i<ₚn):at2 occ t i=Z:=by
  have H:∀m:M,at2 (absenceLoop occ) m t=O→i<ₚm→at2 occ t i=Z:=by
    apply Model.induction (fun m:M=>at2 (absenceLoop occ) m t=O→i<ₚm→at2 occ t i=Z) (by unfold LTh LEq;pra_matrix)
    · intro _ h;exact False.elim (noSuccZ _ h)
    · intro m ih hm hil
      rw [absenceStep] at hm
      have nz:at2 (absenceLoop occ) m t≠Z:=by intro e;rw [e,condZ] at hm;exact Equations.nz _ hm.symm
      rw [condNZ nz] at hm
      rcases ltOrEq (lePred hil) with lt|eq
      · exact ih ((absenceBit occ t m).resolve_left nz) lt
      · subst m;by_cases hn:at2 occ t i=Z
        · exact hn
        · rw [condNZ hn] at hm;exact False.elim (Equations.nz _ hm.symm)
  exact H n h hi
theorem absenceIntro (occ:PR 2)(t:M)(h:∀i:M,at2 occ t i=Z):∀ n:M,at2 (absenceLoop occ) n t=O:=by
  apply Model.induction (fun n:M=>at2 (absenceLoop occ) n t=O) (by pra_matrix)
  · unfold at2 absenceLoop;rw [Equations.recZ,constE];rfl
  · intro n ih;rw [absenceStep,ih,condNZ (show (O:M)≠Z from Equations.nz _),h n,condZ]
def formClosedPR :PR 1:=absenceScan freePR
theorem formClosedExact (a:M)(hv:at1 formHeightPR a≠Z):at1 formClosedPR a=O↔∀i:M,at2 freePR a i=Z:=by
  unfold formClosedPR absenceScan at1;rw [twoE,incE,Equations.proj]
  change at2 (absenceLoop freePR) (S a) a=O↔_
  constructor
  · intro h i;by_cases hi:i<ₚS a
    · exact absenceRead _ _ _ _ h hi
    · exact formFreeAbove i a ((leOrLt (S a) i).resolve_right hi) hv
  · intro h;exact absenceIntro _ _ h _
theorem conditionalZero (a b:M)(h:cond a b O=Z):a=Z∧b=Z:=by
  by_cases z:a=Z
  · rw [z,condZ] at h;exact ⟨z,h⟩
  · rw [condNZ z] at h;exact False.elim (Equations.nz _ h)

end PALogic.Spec.PA.NumericSyntax.Model

namespace PALogic.Spec.PA.Signed.Arithmetic
open Aperture.Bridge Aperture.Code Aperture.PRA Aperture.PRA.Packed
open PALogic.Spec.PA.NumericSyntax PALogic.Spec.PA.NumericSyntax.Model
open PALogic.Spec.PA.Signed.Identity
open PALogic.Spec.PA.Certificate.NumericalCheck.Model
open scoped Aperture.PRA.Packed
variable {M:Type} [Ops M] [Model M]
attribute [local instance] Classical.propDecidable
attribute [local irreducible] qfTruthPR formHeightPR freePR termHeightPR varPR
private theorem litNe (n m:Nat)(h:n≠m):(lit n:M)≠lit m:=fun z=>h (litInjective n m z)

/-- Exact truth of actual closed original formulas is independent of
the packed environment, including nonstandard numerical inputs.
Quantifiers remain inadmissible to the QF evaluator (value zero).
No witness assumption about the environment is required. -/
theorem qfClosedTruth (e e':M):∀ n:M,at1 formHeightPR n≠Z→at1 formClosedPR n=O→qfTruth n e=qfTruth n e':=by
  refine strongQF (fun n:M=>at1 formHeightPR n≠Z→at1 formClosedPR n=O→qfTruth n e=qfTruth n e') (by unfold qfTruth;pra_matrix) ?_
  intro n ih hv hc
  have all:∀i:M,at2 freePR n i=Z:=(formClosedExact _ hv).mp hc
  let k:=F n;let a:=G n;let d:=F a;let c:=G a
  have hp:pairN k a=n:=decodePair _
  have hd:pairN d c=a:=decodePair _
  by_cases h0:k=Z
  · have eq:n=eqN d c:=by unfold eqN;rw [←hp,h0,hd];rfl
    rw [eq,eqN,formAtom _ _ 0 (.inl rfl)] at hv
    obtain ⟨hvd,hvc⟩:=(bPos _ _).mp hv
    have cd:∀i:M,at2 varPR d i=Z:=by intro i;have t:=all i;rw [eq,eqN,freeAtom 0 _ _ _ (.inl rfl)] at t;exact (conditionalZero _ _ t).1
    have cc:∀i:M,at2 varPR c i=Z:=by intro i;have t:=all i;rw [eq,eqN,freeAtom 0 _ _ _ (.inl rfl)] at t;exact (conditionalZero _ _ t).2
    rw [eq,qfEqN,qfEqN,termEvalClosed _ _ _ hvd cd,termEvalClosed _ _ _ hvc cc]
  by_cases h1:k=lit 1
  · have eq:n=ltN d c:=by unfold ltN;rw [←hp,h1,hd]
    rw [eq,ltN,formAtom _ _ 1 (.inr rfl)] at hv
    obtain ⟨hvd,hvc⟩:=(bPos _ _).mp hv
    have cd:∀i:M,at2 varPR d i=Z:=by intro i;have t:=all i;rw [eq,ltN,freeAtom 1 _ _ _ (.inr rfl)] at t;exact (conditionalZero _ _ t).1
    have cc:∀i:M,at2 varPR c i=Z:=by intro i;have t:=all i;rw [eq,ltN,freeAtom 1 _ _ _ (.inr rfl)] at t;exact (conditionalZero _ _ t).2
    rw [eq,qfLtN,qfLtN,termEvalClosed _ _ _ hvd cd,termEvalClosed _ _ _ hvc cc]
  by_cases h3:k=lit 3
  · have hb:d<ₚn:=by rw [←hp,←hd];exact leTrans (leSucc (fstSmall _ _)) (rightStrict _ _ h0)
    have he:c<ₚn:=by rw [←hp,←hd];exact leTrans (leSucc (sndSmall _ _)) (rightStrict _ _ h0)
    have eq:n=impN d c:=by unfold impN;rw [←hp,h3,hd]
    rw [eq,impN,formImp] at hv
    obtain ⟨hvd,hvc⟩:=(bPos _ _).mp hv
    have cd:at1 formClosedPR d=O:=(formClosedExact _ hvd).mpr (by intro i;have t:=all i;rw [eq,impN,freeImp] at t;exact (conditionalZero _ _ t).1)
    have cc:at1 formClosedPR c=O:=(formClosedExact _ hvc).mpr (by intro i;have t:=all i;rw [eq,impN,freeImp] at t;exact (conditionalZero _ _ t).2)
    rw [eq,impN,qfImp,qfImp,ih d hb hvd cd,ih c he hvc cc]
  by_cases h4:k=lit 4
  · have ha:a<ₚn:=by rw [←hp];exact rightStrict _ _ h0
    have eq:n=negN a:=by unfold negN;rw [←hp,h4]
    rw [eq,negN,formNeg] at hv
    have va:at1 formHeightPR a≠Z:=(uPos _).mp hv
    have ca:at1 formClosedPR a=O:=(formClosedExact _ va).mpr (by intro i;have t:=all i;rw [eq,negN,freeNeg] at t;exact t)
    rw [eq,negN,qfNeg,qfNeg,ih a ha va ca]
  rw [←hp,qfOther k a e h0 h1 h3 h4,qfOther k a e' h0 h1 h3 h4]

#print axioms qfClosedTruth
end PALogic.Spec.PA.Signed.Arithmetic

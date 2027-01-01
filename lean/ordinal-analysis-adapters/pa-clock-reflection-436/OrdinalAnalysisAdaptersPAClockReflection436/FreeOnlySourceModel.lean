import PALogic.NumericCheck.ReflectionInputPR
import OrdinalAnalysisAdaptersPAModel436.PAModelGuards
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 6000000
set_option linter.unusedSimpArgs false
namespace PALogic.Spec.PA.NumericSyntax.Model
open Aperture.PRA Aperture.PRA.Packed Aperture.Bridge Aperture.Code
open PALogic.Spec.PA.NumericSyntax
open scoped Aperture.PRA.Packed
variable {M:Type} [Ops M] [Model M]
attribute [local instance] Classical.propDecidable

theorem freeLoopModelStep (n c:M):
    at2 freeOnlyLoop (S n) c=cond (at2 freeOnlyLoop n c) Z
      (if n<ₚlit 2 then O else cond (at2 freePR c n) O Z):=by
  let v:=push (at2 freeOnlyLoop n c) (push n (push c Fin.elim0))
  let ip:PR 3:=.proj 1
  let fp:PR 3:=.proj 2
  let branch:=chooseZero (two freePR fp ip) (constant 1) .zero
  have h_i:eval ip v=n:=by rw [Equations.proj];rfl
  have h_f:eval fp v=c:=by rw [Equations.proj];rfl
  unfold at2 freeOnlyLoop
  rw [Equations.recS]
  change eval (chooseZero (.proj 0) .zero (ltIf ip (constant 2) (constant 1) branch)) v=_
  rw [chooseE,Equations.proj,Equations.zero]
  change cond (at2 freeOnlyLoop n c) Z (eval (ltIf ip (constant 2) (constant 1) branch) v)=_
  by_cases h:n<ₚlit 2
  · rw [ite_eq_left h,ltIfYes _ _ _ _ v (by rw [h_i,constE];exact h),constE];rfl
  · rw [ite_eq_right h,ltIfNo _ _ _ _ v (by rw [h_i,constE];exact (leOrLt (lit 2) n).resolve_right h)]
    unfold branch;rw [chooseE,twoE,h_i,h_f,constE,Equations.zero];rfl

theorem freeOnlyLoopRead (n c i:M)(h:at2 freeOnlyLoop n c=O)(hi:i<ₚn)(h2:lit 2≤ₚi):
    at2 freePR c i=Z:=by
  have all:∀m:M,at2 freeOnlyLoop m c=O→i<ₚm→at2 freePR c i=Z:=by
    apply Model.induction (fun m=>at2 freeOnlyLoop m c=O→i<ₚm→at2 freePR c i=Z)
      (by unfold LTh LEq;pra_matrix)
    · intro _ hi;exact False.elim (noSuccZ _ hi)
    · intro m ih hm hil
      rw [freeLoopModelStep] at hm
      have prev:at2 freeOnlyLoop m c≠Z:=by intro e;rw [e,condZ] at hm;exact Equations.nz _ hm.symm
      rw [condNZ prev] at hm
      rcases ltOrEq (lePred hil) with lt|eq
      · -- Recover exact prior acceptance from the Boolean course invariant.
        have bit:∀j:M,at2 freeOnlyLoop j c=Z∨at2 freeOnlyLoop j c=O:=by
          apply Model.induction (fun j=>at2 freeOnlyLoop j c=Z∨at2 freeOnlyLoop j c=O) (by pra_matrix)
          · right;unfold at2 freeOnlyLoop;rw [Equations.recZ,constE];rfl
          · intro j _
            rw [freeLoopModelStep]
            by_cases e:at2 freeOnlyLoop j c=Z
            · rw [e,condZ];exact .inl rfl
            · rw [condNZ e];split
              · exact .inr rfl
              · by_cases f:at2 freePR c j=Z
                · rw [f,condZ];exact .inr rfl
                · rw [condNZ f];exact .inl rfl
        exact ih ((bit m).resolve_left prev) lt
      · subst m
        have no:¬i<ₚlit 2:=fun lt=>notLT i (leTrans lt h2)
        rw [ite_eq_right no] at hm
        by_cases e:at2 freePR c i=Z
        · exact e
        · rw [condNZ e] at hm;exact False.elim (Equations.nz _ hm.symm)
  exact all n h hi

/-- Forward reading of the actual free-only-two numerical guard on
arbitrary model syntax. Outside the bounded scan, the original
free-variable upper bound applies. -/
theorem freeOnlySourceRead (c:M)(hc:at1 formHeightPR c≠Z)(h:at1 freeOnlyPR c=O)
    (i:M)(h0:i≠Z)(h1:i≠O):at2 freePR c i=Z:=by
  by_cases ht:i<ₚS c
  · have hh:at2 freeOnlyLoop (S c) c=O:=by unfold at1 freeOnlyPR at h;rw [twoE,incE,Equations.proj] at h;exact h
    have hi:lit 2≤ₚi:=by
      rcases casesZS i with e|⟨j,e⟩
      · exact False.elim (h0 e)
      · rw [e];rcases casesZS j with e0|⟨k,ek⟩
        · exact False.elim (h1 (by rw [e,e0];rfl))
        · rw [ek];exact leSucc (leSucc (leZ _))
    exact freeOnlyLoopRead _ _ _ hh ht hi
  · exact formFreeAbove i c (leOrLt (S c) i |>.resolve_right ht) hc
#print axioms freeOnlySourceRead
end PALogic.Spec.PA.NumericSyntax.Model

import OrdinalAnalysisAdaptersPAModel436.SourceGroundingConnectives
import OrdinalAnalysisAdaptersPAModel436.PAModelSubCommuteInserted
import OrdinalAnalysisAdaptersPAModel436.PAModelSafeTermWeaken
import OrdinalAnalysisAdaptersPAModel436.PAModelSubComposeFree
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 8000000
namespace PALogic.Spec.PA.NumericSyntax.Model
open Aperture.PRA Aperture.PRA.Packed Aperture.PRA.Packed.Rows Aperture.Bridge Aperture.Code
open Aperture.PRA.Packed.WordIndex
open PALogic.Spec.PA.Certificate.NumericalCheck PALogic.Spec.PA.NumericSyntax
open scoped Aperture.PRA.Packed
attribute [local instance] Classical.propDecidable
variable {M:Type} [Ops M] [Aperture.PRA.Model M]
attribute [local irreducible] formHeightPR formSubPR termHeightPR termSubPR freePR varPR numeralRaw wordGetDPR safePR

def termGroundRangeStep:PR 4:=two termSubPR (.proj 0) (Aperture.Code.pair (.proj 1) (one numeralRaw (two wordGetDPR (.proj 1) (.proj 3))))
def termGroundRangePR:PR 3:=.recN (.proj 0) termGroundRangeStep
abbrev termGroundRange (k t e:M):=at3 termGroundRangePR k t e
abbrev termGroundSub (i n t:M):=at2 termSubPR t (pairN i (at1 numeralRaw n))
abbrev groundTerm (t e:M):=termGroundRange (S t) t e

def groundTermPR {k:Nat}(t e:PR k):PR k:=.comp termGroundRangePR (Fin.cases (inc t) (Fin.cases t (fun _=>e)))
theorem groundTermPrinter {k:Nat}(t e:PR k)(v:Fin k→M):eval (groundTermPR t e) v=groundTerm (eval t v) (eval e v):=by
  unfold groundTermPR groundTerm termGroundRange at3
  rw [Equations.comp]
  congr 1
  funext j;refine Fin.cases ?_ (fun j=>Fin.cases ?_ (fun j=>Fin.cases ?_ (fun j=>j.elim0) j) j) j <;> simp only [Fin.cases_zero,Fin.cases_succ,incE] <;> rfl

theorem termGroundZero (t e:M):termGroundRange Z t e=t:=by
  unfold termGroundRange termGroundRangePR at3;rw [Equations.recZ,Equations.proj];rfl

theorem termGroundSucc (k t e:M):termGroundRange (S k) t e=termGroundSub k (at2 wordGetDPR k e) (termGroundRange k t e):=by
  change eval termGroundRangePR (push (S k) (push t (push e Fin.elim0)))=_
  unfold termGroundRangePR;rw [Equations.recS]
  unfold termGroundRangeStep;simp only [twoE,pairE,oneE,Equations.proj];rfl

theorem termGroundValid (t e:M)(ht:at1 termHeightPR t≠Z):∀ k:M,at1 termHeightPR (termGroundRange k t e)≠Z:=by
  apply Aperture.PRA.Model.induction (fun k:M=>at1 termHeightPR (termGroundRange k t e)≠Z) (by pra_matrix)
  · rw [termGroundZero];exact ht
  · intro k ih;rw [termGroundSucc]
    exact termSubHeight _ _ (by rw [numeralHeight];exact Equations.nz _) _ ih

theorem termGroundFreePreserved (t e z:M)(ht:at1 termHeightPR t≠Z)(hf:at2 varPR t z=Z):∀ k:M,at2 varPR (termGroundRange k t e) z=Z:=by
  apply Aperture.PRA.Model.induction (fun k:M=>at2 varPR (termGroundRange k t e) z=Z) (by pra_matrix)
  · rw [termGroundZero];exact hf
  · intro k ih;rw [termGroundSucc];exact termFreePreserved _ _ _ (numeralNoVar _ _) _ (termGroundValid t e ht k) ih

theorem termGroundRemoves (t e z:M)(ht:at1 termHeightPR t≠Z):∀ k:M,z<ₚk→at2 varPR (termGroundRange k t e) z=Z:=by
  apply Aperture.PRA.Model.induction (fun k:M=>z<ₚk→at2 varPR (termGroundRange k t e) z=Z) (by unfold LTh LEq;pra_matrix)
  · intro h;exact False.elim (noSuccZ _ h)
  · intro k ih hz;rw [termGroundSucc]
    rcases ltOrEq (lePred hz) with l|eq
    · exact termFreePreserved _ _ _ (numeralNoVar _ _) _ (termGroundValid t e ht k) (ih l)
    · subst z;exact termFreeRemoved _ _ (numeralNoVar _ _) _ (termGroundValid t e ht k)

theorem termGroundStable (t e b:M)(ht:at1 termHeightPR t≠Z)(tb:t<ₚb):∀ j:M,termGroundRange (b⊕ₚj) t e=termGroundRange b t e:=by
  apply Aperture.PRA.Model.induction (fun j:M=>termGroundRange (b⊕ₚj) t e=termGroundRange b t e) (by pra_matrix)
  · rw [addZ]
  · intro j ih;rw [addS,termGroundSucc,ih]
    exact termSubAbsent _ _ _ (termGroundValid t e ht b) (termGroundFreePreserved t e _ ht (termFreeAbove _ _ (leTrans tb (leParts _ _)) ht) b)

theorem termGroundAt (t e k:M)(ht:at1 termHeightPR t≠Z)(h:t<ₚk):termGroundRange k t e=groundTerm t e:=by
  unfold groundTerm
  have q:=termGroundStable t e (S t) ht (leR (S t)) (k⊖ₚS t)
  rwa [invSub _ _ h] at q

theorem groundTermClosed (t e z:M)(ht:at1 termHeightPR t≠Z):at2 varPR (groundTerm t e) z=Z:=by
  rcases leOrLt (S t) z with h|h
  · exact termGroundFreePreserved t e z ht (termFreeAbove _ _ h ht) _
  · exact termGroundRemoves t e z ht _ h

/-- Literal paired grounding at a common count; exact under the original
capture guard, and robust to arbitrary model-sized binder indices. -/
theorem groundSubstitutionRange (a t e x:M)(ha:at1 formHeightPR a≠Z)(ht:at1 termHeightPR t≠Z)
    (hs:at2 safePR a (pairN x t)≠Z):∀ k:M,
    groundRange k (at2 formSubPR a (pairN x t)) e=
      at2 formSubPR (groundExceptRange k a e x) (pairN x (termGroundRange k t e)) :=by
  apply Aperture.PRA.Model.induction (fun k:M=>groundRange k (at2 formSubPR a (pairN x t)) e=
    at2 formSubPR (groundExceptRange k a e x) (pairN x (termGroundRange k t e))) (by pra_matrix)
  · rw [groundRangeZero,groundExceptZero,termGroundZero]
  · intro k ih;rw [groundRangeSucc,groundExceptSucc,termGroundSucc,ih]
    have ap:=groundExceptValid a e x ha k
    have tp:=termGroundValid t e ht k
    let A:=groundExceptRange k a e x
    let T:=termGroundRange k t e
    let U:=at1 numeralRaw (at2 wordGetDPR k e)
    have uv:at1 termHeightPR U≠Z:=by unfold U;rw [numeralHeight];exact Equations.nz _
    have safeA:at2 safePR A (pairN x T)≠Z:=by
      have safeRange:∀ j:M,at2 safePR (groundExceptRange j a e x) (pairN x t)=at2 safePR a (pairN x t):=by
        apply Aperture.PRA.Model.induction (fun j:M=>at2 safePR (groundExceptRange j a e x) (pairN x t)=at2 safePR a (pairN x t)) (by pra_matrix)
        · rw [groundExceptZero]
        · intro j ij;rw [groundExceptSucc];split
          · exact ij
          · rw [show groundSub j (at2 wordGetDPR j e) (groundExceptRange j a e x)=at2 formSubPR (groundExceptRange j a e x) (pairN j (at1 numeralRaw (at2 wordGetDPR j e))) from rfl,safeSubInvariant _ _ _ _ _ (groundExceptValid a e x ha j),ij]
      exact safeTermWeaken x t T (fun b h=>termGroundFreePreserved t e b ht h k) A ap (by unfold A;rw [safeRange];exact hs)
    by_cases hk:k=x
    · rw [ite_eq_left hk]
      subst k
      change at2 formSubPR (at2 formSubPR A (pairN x T)) (pairN x U)=at2 formSubPR A (pairN x (at2 termSubPR T (pairN x U)))
      apply formComposeFree _ _ _ _ _ ap (.inl rfl)
      have ss:=safeSelf x (pairN Z x) A (fun y h=>by rw [varVar,ite_eq_right h]) ap
      rw [ss];exact Equations.nz _
    · rw [ite_eq_right hk]
      exact formSubCommuteInserted x T k U (Ne.symm hk) tp uv (numeralNoVar _ _) A ap safeA

#print axioms groundTermClosed
#print axioms groundSubstitutionRange
end PALogic.Spec.PA.NumericSyntax.Model

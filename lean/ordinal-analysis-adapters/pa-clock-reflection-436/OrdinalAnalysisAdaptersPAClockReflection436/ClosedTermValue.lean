import OrdinalAnalysisAdaptersPAClockReflection436.SourceTermSubstitution
import OrdinalAnalysisAdaptersPAModel436.PAModelGuards
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 8000000
set_option linter.unusedSimpArgs false
namespace PALogic.Spec.PA.NumericSyntax.Model
open Aperture.Bridge Aperture.Code Aperture.PRA Aperture.PRA.Packed
open PALogic.Spec.PA.NumericSyntax PALogic.Spec.PA.Certificate.NumericalCheck
open scoped Aperture.PRA.Packed
variable {M:Type} [Ops M] [Aperture.PRA.Model M]
attribute [local instance] Classical.propDecidable
attribute [local irreducible] termHeightPR varPR termEvalPR
/-- Bounded numerical scan for absence of any variable in a raw term.
This is a primitive-recursive guard, not an external universal
predicate inserted into QF induction. -/
def termClosedLoop :PR 2:=.recN (constant 1)
  (chooseZero (.proj 0) .zero (chooseZero (two varPR (.proj 2) (.proj 1)) (constant 1) .zero))
def termClosedPR :PR 1:=two termClosedLoop (inc (.proj 0)) (.proj 0)

theorem termClosedStep (n t:M):at2 termClosedLoop (S n) t=cond (at2 termClosedLoop n t) Z (cond (at2 varPR t n) O Z):=by
  unfold at2 termClosedLoop
  rw [Equations.recS]
  simp only [chooseE,Equations.proj,Equations.zero,twoE,constE]
  rfl

theorem termClosedBit (t:M):∀n:M,at2 termClosedLoop n t=Z∨at2 termClosedLoop n t=O:=by
  apply Model.induction (fun n=>at2 termClosedLoop n t=Z∨at2 termClosedLoop n t=O) (by pra_matrix)
  · right;unfold at2 termClosedLoop;rw [Equations.recZ,constE];rfl
  · intro n _;rw [termClosedStep];by_cases h:at2 termClosedLoop n t=Z
    · rw [h,condZ];exact .inl rfl
    · rw [condNZ h];by_cases h':at2 varPR t n=Z
      · rw [h',condZ];exact .inr rfl
      · rw [condNZ h'];exact .inl rfl

theorem termClosedRead (n t i:M)(h:at2 termClosedLoop n t=O)(hi:i<ₚn):at2 varPR t i=Z:=by
  have H:∀ m:M,at2 termClosedLoop m t=O→i<ₚm→at2 varPR t i=Z:=by
    apply Model.induction (fun m=>at2 termClosedLoop m t=O→i<ₚm→at2 varPR t i=Z) (by unfold LTh LEq;pra_matrix)
    · intro _ hi;exact False.elim (noSuccZ _ hi)
    · intro m ih hm hil
      rw [termClosedStep] at hm
      have nz:at2 termClosedLoop m t≠Z:=by intro e;rw [e,condZ] at hm;exact Equations.nz _ hm.symm
      rw [condNZ nz] at hm
      rcases ltOrEq (lePred hil) with lt|eq
      · exact ih ((termClosedBit t m).resolve_left nz) lt
      · subst m
        by_cases hn:at2 varPR t i=Z
        · exact hn
        · rw [condNZ hn] at hm;exact False.elim (Equations.nz _ hm.symm)
  exact H n h hi

theorem termClosedIntro (t:M)(h:∀i:M,at2 varPR t i=Z):∀n:M,at2 termClosedLoop n t=O:=by
  apply Model.induction (fun n=>at2 termClosedLoop n t=O) (by pra_matrix)
  · unfold at2 termClosedLoop;rw [Equations.recZ,constE];rfl
  · intro n ih;rw [termClosedStep,ih,condNZ (show (O:M)≠Z from Equations.nz _),h n,condZ]

theorem termClosedExact (t:M)(hv:at1 termHeightPR t≠Z):at1 termClosedPR t=O↔∀i:M,at2 varPR t i=Z:=by
  unfold termClosedPR at1;rw [twoE,incE,Equations.proj]
  change at2 termClosedLoop (S t) t=O↔_
  constructor
  · intro h i;by_cases hi:i<ₚS t
    · exact termClosedRead _ _ _ h hi
    · exact termFreeAbove i t ((leOrLt (S t) i).resolve_right hi) hv
  · intro h;exact termClosedIntro t h _

/-- The numerical evaluator of a valid closed raw term is independent
of its supplied packed environment, in every PRA model. Strong QF
induction is on the real numerical term code and the PR closed guard. -/
theorem termEvalClosed (t e e':M)(ht:at1 termHeightPR t≠Z)(hc:∀i:M,at2 varPR t i=Z):at2 termEvalPR t e=at2 termEvalPR t e':=by
  have H:∀ n:M,at1 termHeightPR n≠Z→at1 termClosedPR n=O→at2 termEvalPR n e=at2 termEvalPR n e':=by
    apply strongQF (fun n:M=>at1 termHeightPR n≠Z→at1 termClosedPR n=O→at2 termEvalPR n e=at2 termEvalPR n e') (by pra_matrix)
    intro n ih hv hcl
    have all:∀i:M,at2 varPR n i=Z:=(termClosedExact n hv).mp hcl
    let k:=F n;let a:=G n
    have en:pairN k a=n:=decodePair _
    by_cases h0:k=Z
    · have hr:=all a;rw [←en,h0,varVar,ite_eq_left rfl] at hr;exact False.elim (Equations.nz _ hr)
    by_cases h1:k=lit 1
    · by_cases ha:a=Z
      · rw [←en,h1,ha,evalZero,evalZero]
      · exact False.elim (hv (by rw [←en,h1];exact termZeroOther a ha))
    by_cases h2:k=lit 2
    · have ha:a<ₚn:=by rw [←en];exact rightStrict _ _ h0
      have hgt:at1 termHeightPR a≠Z:=by rw [←en,h2,termSucc] at hv;exact (uPos _).mp hv
      have hc':∀i:M,at2 varPR a i=Z:=by intro i;have h:=all i;rw [←en,h2,varSucc] at h;exact h
      rw [←en,h2,evalSucc,evalSucc,ih a ha hgt ((termClosedExact _ hgt).mpr hc')]
    by_cases h3:k=lit 3
    · let b:=F a;let c:=G a
      have ea:pairN b c=a:=decodePair _
      have hb:b<ₚn:=by rw [←en,←ea];exact leTrans (leSucc (fstSmall _ _)) (rightStrict _ _ h0)
      have hd:c<ₚn:=by rw [←en,←ea];exact leTrans (leSucc (sndSmall _ _)) (rightStrict _ _ h0)
      rw [←en,h3,←ea,termBinary _ _ 3 (.inl rfl)] at hv
      obtain ⟨vb,vc⟩:=(bPos _ _).mp hv
      have cl:∀i:M,at2 varPR b i=Z∧at2 varPR c i=Z:=by intro i;have h:=all i;rw [←en,h3,←ea,varBinary 3 _ _ _ (.inl rfl)] at h;exact orZero _ _ h
      rw [←en,h3,←ea,evalAdd,evalAdd,ih b hb vb ((termClosedExact _ vb).mpr (fun i=>(cl i).1)),ih c hd vc ((termClosedExact _ vc).mpr (fun i=>(cl i).2))]
    by_cases h4:k=lit 4
    · let b:=F a;let c:=G a
      have ea:pairN b c=a:=decodePair _
      have hb:b<ₚn:=by rw [←en,←ea];exact leTrans (leSucc (fstSmall _ _)) (rightStrict _ _ h0)
      have hd:c<ₚn:=by rw [←en,←ea];exact leTrans (leSucc (sndSmall _ _)) (rightStrict _ _ h0)
      rw [←en,h4,←ea,termBinary _ _ 4 (.inr rfl)] at hv
      obtain ⟨vb,vc⟩:=(bPos _ _).mp hv
      have cl:∀i:M,at2 varPR b i=Z∧at2 varPR c i=Z:=by intro i;have h:=all i;rw [←en,h4,←ea,varBinary 4 _ _ _ (.inr rfl)] at h;exact orZero _ _ h
      rw [←en,h4,←ea,evalMul,evalMul,ih b hb vb ((termClosedExact _ vb).mpr (fun i=>(cl i).1)),ih c hd vc ((termClosedExact _ vc).mpr (fun i=>(cl i).2))]
    exact False.elim (hv (en ▸ termOther k a h0 h1 h2 h3 h4))
  exact H t ht ((termClosedExact _ ht).mpr hc)
#print axioms termClosedExact
#print axioms termEvalClosed
end PALogic.Spec.PA.NumericSyntax.Model

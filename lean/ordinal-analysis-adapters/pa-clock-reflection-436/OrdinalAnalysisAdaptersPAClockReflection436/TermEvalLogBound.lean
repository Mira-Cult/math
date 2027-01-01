import OrdinalAnalysisAdaptersPAModel436.TermWeight
import OrdinalAnalysisAdaptersPAClockReflection436.GraphFalseTermBound
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 18000000
set_option linter.unusedSimpArgs false
namespace PALogic.Spec.PA.NumericSyntax.Model
open Aperture.Bridge Aperture.Code Aperture.PRA Aperture.PRA.Packed
open PALogic.Spec.PA.NumericSyntax PALogic.Spec.PA.Certificate.NumericalCheck
open PALogic.Spec.PA.Certificate.NumericalCheck.Model
open PALogic.Spec.PA.Signed.Preproof (power3 power3Zero power3Succ power3Growth power3Mono)
open PALogic.Spec.PA.Signed.FalsePlan
open L2Logic.CodedOmega.Literal.L2Transfer.ArithLaws
open scoped Aperture.PRA.Packed
variable {M:Type} [Ops M] [Model M]
attribute [local instance] Classical.propDecidable
attribute [local irreducible] termHeightPR termEvalPR
private theorem litNe (a b:Nat)(h:a≠b):(lit a:M)≠lit b:=fun e=>h (litInjective a b e)

/-- Original raw term value bound, in every (including nonstandard)
PRA model. This induction is on the original numerical term code,
with the actual source term weight; the large grounded numeral is
never bounded in terms of its expanded length. The environment bound
is a fixed external hypothesis, not part of the quantifier-free
strong-induction matrix. -/
theorem termEvalLogBound (e x:M)(env:∀ i:M,at2 wordGetDPR i e≤ₚpower3 x):
    ∀ n:M,at1 termHeightPR n≠Z→at2 termEvalPR n e≤ₚpower3 (timesM (termWeight n) (S x)):=by
  apply strongQF (fun n:M=>at1 termHeightPR n≠Z→at2 termEvalPR n e≤ₚpower3 (timesM (termWeight n) (S x)))
    (by unfold power3 timesM termWeight LEq;pra_matrix)
  intro n ih hv
  let k:=F n;let a:=G n;let b:=F a;let c:=G a
  have hp:pairN k a=n:=decodePair _
  have hd:pairN b c=a:=decodePair _
  by_cases h0:k=Z
  · rw [←hp,h0,evalVar,weightVar,mulMOneLeft]
    exact leTrans (env a) (power3Mono _ _ (leStep _))
  by_cases h1:k=lit 1
  · have az:a=Z:=by
      by_cases e:a=Z
      · exact e
      · rw [←hp,h1,termZeroOther _ e] at hv;exact False.elim (hv rfl)
    rw [←hp,h1,az,evalZero];exact leZ _
  by_cases h2:k=lit 2
  · have ha:a<ₚn:=by rw [←hp];exact rightStrict _ _ h0
    rw [←hp,h2,termSucc] at hv
    have bound:=ih a ha ((uPos _).mp hv)
    rw [←hp,h2,evalSucc,weightSucc,timesMSucc]
    have le:S (timesM (termWeight a) (S x))≤ₚtimesM (termWeight a) (S x)⊕ₚS x:=by rw [addS];exact leSucc (leParts _ _)
    exact leTrans (leSucc bound) (leTrans (nextPowBound _) (power3Mono _ _ le))
  by_cases h3:k=lit 3
  · have hb:b<ₚn:=by rw [←hp,←hd];exact leTrans (leSucc (fstSmall _ _)) (rightStrict _ _ h0)
    have hc:c<ₚn:=by rw [←hp,←hd];exact leTrans (leSucc (sndSmall _ _)) (rightStrict _ _ h0)
    rw [←hp,h3,←hd,termBinary _ _ 3 (.inl rfl)] at hv
    obtain ⟨vb,vc⟩:=(bPos _ _).mp hv
    have h:=ih b hb vb
    have j:=ih c hc vc
    rw [←hp,h3,←hd,evalAdd,weightBinary _ _ 3 (.inl rfl),timesMSucc,mulMAddLeft]
    have le:S (timesM (termWeight b) (S x)⊕ₚtimesM (termWeight c) (S x))≤ₚ
        (timesM (termWeight b) (S x)⊕ₚtimesM (termWeight c) (S x))⊕ₚS x:=by rw [addS];exact leSucc (leParts _ _)
    exact leTrans (leTrans (leAddRight h _) (leAddLeft _ j)) (leTrans (doublePowBound _ _) (power3Mono _ _ le))
  by_cases h4:k=lit 4
  · have hb:b<ₚn:=by rw [←hp,←hd];exact leTrans (leSucc (fstSmall _ _)) (rightStrict _ _ h0)
    have hc:c<ₚn:=by rw [←hp,←hd];exact leTrans (leSucc (sndSmall _ _)) (rightStrict _ _ h0)
    rw [←hp,h4,←hd,termBinary _ _ 4 (.inr rfl)] at hv
    obtain ⟨vb,vc⟩:=(bPos _ _).mp hv
    have h:=ih b hb vb
    have j:=ih c hc vc
    rw [←hp,h4,←hd,evalMul,weightBinary _ _ 4 (.inr rfl),timesMSucc,mulMAddLeft]
    change timesM (at2 termEvalPR b e) (at2 termEvalPR c e)≤ₚ_
    have m:timesM (at2 termEvalPR b e) (at2 termEvalPR c e)≤ₚtimesM
        (power3 (timesM (termWeight b) (S x))) (power3 (timesM (termWeight c) (S x))):=by
      apply leTrans (mulMLe _ _ _ h)
      rw [mulMComm _ (at2 termEvalPR c e),mulMComm _ (power3 (timesM (termWeight c) (S x)))]
      exact mulMLe _ _ _ j
    rw [←pow3Mul] at m
    exact leTrans m (power3Mono _ _ (leParts _ _))
  exact False.elim (hv (hp ▸ termOther k a h0 h1 h2 h3 h4))

/-- The reusable fixed-original-code reserve, for an actual canonical
term field t bounded by D. A separate enclosing source frame may
choose B=S D or any larger checked bound. -/
theorem canonicalTermLogBound (t B e x:M)(h:VTerm t)(hb:termWeight (G t)≤ₚB)
    (env:∀i:M,at2 wordGetDPR i e≤ₚpower3 x):
    at2 termEvalPR (G t) e≤ₚpower3 (timesM B (S x)):=by
  exact leTrans (termEvalLogBound e x env _ ((vTermIff t).mp h).2)
    (power3Mono _ _ (mulMLe _ _ _ hb))

theorem canonicalTermCodeLogBound (t D e x:M)(h:VTerm t)(hb:t≤ₚD)
    (env:∀i:M,at2 wordGetDPR i e≤ₚpower3 x):
    at2 termEvalPR (G t) e≤ₚpower3 (timesM (S D) (S x)):=
  canonicalTermLogBound t _ _ _ h (weightCanonicalBound t D h hb) env

#print axioms termEvalLogBound
#print axioms canonicalTermCodeLogBound
end PALogic.Spec.PA.NumericSyntax.Model

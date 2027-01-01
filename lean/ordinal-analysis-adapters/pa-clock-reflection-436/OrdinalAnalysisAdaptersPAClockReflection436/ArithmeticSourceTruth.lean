import OrdinalAnalysisAdaptersPAClockReflection436.ArithmeticTruthValidity
import OrdinalAnalysisAdaptersPAModel436.SourceTermValueModel
import OrdinalAnalysisAdaptersPAModel436.NumeralArithmeticProof
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 6000000
set_option linter.unusedSimpArgs false
namespace PALogic.Spec.PA.Signed.Arithmetic
open Aperture.Bridge Aperture.Code Aperture.PRA Aperture.PRA.Packed
open PALogic.Spec.PA.Signed.Identity PALogic.Spec.PA.NumericSyntax PALogic.Spec.PA.NumericSyntax.Model
open PALogic.Spec.PA.Certificate.NumericalCheck.Model
open scoped Aperture.PRA.Packed
variable {M:Type} [Ops M] [Model M]
attribute [local instance] Classical.propDecidable
attribute [local irreducible] qfTruthPR termEvalPR

private theorem litNe (n m:Nat)(h:n≠m):(lit n:M)≠lit m:=fun z=>h (litInjective n m z)
@[local simp] private theorem oNZ : (O:M)≠Z:=litNe 1 0 (by decide)
@[local simp] private theorem twoNZ : (lit 2:M)≠Z:=litNe 2 0 (by decide)
@[local simp] private theorem oNeTwo : (O:M)≠lit 2:=litNe 1 2 (by decide)
@[local simp] private theorem twoNeO : (lit 2:M)≠O:=litNe 2 1 (by decide)

theorem qfEqN (a b e:M):qfTruth (eqN a b) e=if at2 termEvalPR a e=at2 termEvalPR b e then O else lit 2:=by
  unfold eqN;rw [qfAtom 0 (.inl rfl)]
  exact if_congr (atomEqExact _ _ _) rfl rfl
theorem qfLtN (a b e:M):qfTruth (ltN a b) e=if at2 termEvalPR a e<ₚat2 termEvalPR b e then O else lit 2:=by
  unfold ltN;rw [qfAtom 1 (.inr rfl)]
  exact if_congr (atomLtExact _ _ _) rfl rfl

theorem qfImpN (a b e:M):qfTruth (impN a b) e= if qfTruth a e=Z then Z else if qfTruth b e=Z then Z else if qfTruth a e=lit 2 then O else qfTruth b e:=qfImp _ _ _
theorem qfNegN (a e:M):qfTruth (negN a) e=if qfTruth a e=O then lit 2 else if qfTruth a e=lit 2 then O else Z:=qfNeg _ _

theorem qfIffSame (a b e:M)(h:qfTruth a e=qfTruth b e)(nz:qfTruth a e≠Z):qfTruth (iffN a b) e=O:=by
  unfold iffN andN
  simp only [qfImpN,qfNegN,h]
  rcases (qfTruthBit e b).resolve_left (h ▸ nz) with t|t <;> rw [t] <;>
    simp [oNZ,twoNZ,oNeTwo,twoNeO]

theorem eqReflTruth (t e:M):qfTruth (eqN t t) e=O:=by rw [qfEqN,ite_eq_left rfl]
theorem pa1Truth (t e:M):qfTruth (negN (eqN (succN t) zeroN)) e=O:=by
  rw [qfNegN,qfEqN,show at2 termEvalPR (succN t) e=S (at2 termEvalPR t e) from evalSucc _ _,show at2 termEvalPR zeroN e=Z from evalZero _,ite_eq_right (Equations.nz _)]
  simp
theorem pa2Truth (t u e:M):qfTruth (impN (eqN (succN t) (succN u)) (eqN t u)) e=O:=by
  rw [qfImpN,qfEqN,qfEqN,show at2 termEvalPR (succN t) e=S (at2 termEvalPR t e) from evalSucc _ _,show at2 termEvalPR (succN u) e=S (at2 termEvalPR u e) from evalSucc _ _]
  by_cases h:at2 termEvalPR t e=at2 termEvalPR u e
  · rw [ite_eq_left h,ite_eq_left (congrArg S h)];simp
  · rw [ite_eq_right h,ite_eq_right (fun q=>h (Equations.inj _ _ q))];simp
theorem pa3Truth (t e:M):qfTruth (eqN (addN t zeroN) t) e=O:=by
  rw [qfEqN,show at2 termEvalPR (addN t zeroN) e=at2 termEvalPR t e⊕ₚat2 termEvalPR zeroN e from evalAdd _ _ _,show at2 termEvalPR zeroN e=Z from evalZero _,addZ,ite_eq_left rfl]
theorem pa4Truth (t u e:M):qfTruth (eqN (addN t (succN u)) (succN (addN t u))) e=O:=by
  rw [qfEqN,show at2 termEvalPR (addN t (succN u)) e=at2 termEvalPR t e⊕ₚat2 termEvalPR (succN u) e from evalAdd _ _ _,show at2 termEvalPR (succN u) e=S (at2 termEvalPR u e) from evalSucc _ _,show at2 termEvalPR (succN (addN t u)) e=S (at2 termEvalPR (addN t u) e) from evalSucc _ _,show at2 termEvalPR (addN t u) e=at2 termEvalPR t e⊕ₚat2 termEvalPR u e from evalAdd _ _ _,addS,ite_eq_left rfl]
theorem pa5Truth (t e:M):qfTruth (eqN (mulN t zeroN) zeroN) e=O:=by
  rw [qfEqN,show at2 termEvalPR (mulN t zeroN) e=at2 mulPR (at2 termEvalPR t e) (at2 termEvalPR zeroN e) from evalMul _ _ _,show at2 termEvalPR zeroN e=Z from evalZero _,modelMulRightZero,ite_eq_left rfl]
theorem pa6Truth (t u e:M):qfTruth (eqN (mulN t (succN u)) (addN (mulN t u) t)) e=O:=by
  rw [qfEqN,show at2 termEvalPR (mulN t (succN u)) e=at2 mulPR (at2 termEvalPR t e) (at2 termEvalPR (succN u) e) from evalMul _ _ _,show at2 termEvalPR (succN u) e=S (at2 termEvalPR u e) from evalSucc _ _,show at2 termEvalPR (addN (mulN t u) t) e=at2 termEvalPR (mulN t u) e⊕ₚat2 termEvalPR t e from evalAdd _ _ _,show at2 termEvalPR (mulN t u) e=at2 mulPR (at2 termEvalPR t e) (at2 termEvalPR u e) from evalMul _ _ _,modelMulRightSucc,ite_eq_left rfl]
theorem ltZeroTruth (t e:M):qfTruth (negN (ltN t zeroN)) e=O:=by
  rw [qfNegN,qfLtN,show at2 termEvalPR zeroN e=Z from evalZero _,ite_eq_right (show ¬at2 termEvalPR t e<ₚZ from noSuccZ _)]
  simp
theorem ltSuccTruth (t u e:M):qfTruth (iffN (ltN t (succN u)) (orN (ltN t u) (eqN t u))) e=O:=by
  apply qfIffSame
  · unfold orN
    rw [qfImpN,qfNegN,qfLtN,qfLtN,qfEqN,show at2 termEvalPR (succN u) e=S (at2 termEvalPR u e) from evalSucc _ _]
    let a:=at2 termEvalPR t e
    let b:=at2 termEvalPR u e
    rcases leOrLt a b with h|h
    · have hs:a<ₚS b:=leSucc h
      rcases ltOrEq h with l|eq
      · have ne:a≠b:=ltNe l
        rw [ite_eq_left hs,ite_eq_left l,ite_eq_right ne]
        simp [oNZ,twoNZ,oNeTwo,twoNeO]
      · have nl:¬a<ₚb:=by rw [eq];exact notLT _
        rw [ite_eq_left hs,ite_eq_right nl,ite_eq_left eq]
        simp [oNZ,twoNZ,oNeTwo,twoNeO]
    · have ns:¬a<ₚS b:=fun z=>notLT b (leTrans h (lePred z))
      have nl:¬a<ₚb:=fun z=>notLT b (leTrans h (leTrans (leStep _) z))
      have ne:a≠b:=fun z=>notLT b (z ▸ h)
      rw [ite_eq_right ns,ite_eq_right nl,ite_eq_right ne]
      simp [oNZ,twoNZ,oNeTwo,twoNeO]
  · rw [qfLtN];split <;> first | exact litNe 1 0 (by decide) | exact litNe 2 0 (by decide)

#print axioms eqReflTruth
#print axioms pa1Truth
#print axioms pa2Truth
#print axioms pa3Truth
#print axioms pa4Truth
#print axioms pa5Truth
#print axioms pa6Truth
#print axioms ltZeroTruth
#print axioms ltSuccTruth
end PALogic.Spec.PA.Signed.Arithmetic

import OrdinalAnalysisAdaptersPAModel436.SourceTermValueModel
import OrdinalAnalysisAdaptersPAModel436.PASyntaxConstructorModel
import OrdinalAnalysisAdaptersPAModel436.PASyntaxHeightModel
import OrdinalAnalysisAdaptersPAModel436.PAModelGuards
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 16000000
set_option linter.unusedSimpArgs false
namespace PALogic.Spec.PA.NumericSyntax.Model
open Aperture.Bridge Aperture.Code Aperture.PRA Aperture.PRA.Packed
open Aperture.PRA.Packed.Course Aperture.PRA.Packed.Course.ParamRow
open PALogic.Spec.PA.NumericSyntax PALogic.Spec.PA.Certificate.NumericalCheck
open PALogic.Spec.PA.Certificate.NumericalCheck.Model
open scoped Aperture.PRA.Packed
variable {M:Type} [Ops M] [Model M]
attribute [local instance] Classical.propDecidable
attribute [local irreducible] termHeightPR
/-- Original raw PA term node count. The recursion is a numerical
course on the literal raw term code, not on the value or the huge
grounded numeral obtained later. -/
def termWeightStep :PR 3:=
  chooseZero pK (constant 1)
    (eqIf pK (constant 1) (constant 1)
      (eqIf pK (constant 2) (inc (pLook pA))
        (eqIf pK (constant 3) (inc (add (pLook pL) (pLook pR)))
          (eqIf pK (constant 4) (inc (add (pLook pL) (pLook pR))) .zero))))
def termWeightPR :PR 1:=two (paramCoursePR termWeightStep) (.proj 0) .zero
def termWeight (a:M):M:=at1 termWeightPR a
theorem termWeightRow (a:M):termWeight a=eval termWeightStep (pRow termWeightStep a Z):=by
  unfold termWeight termWeightPR at1;rw [twoE,Equations.proj,Equations.zero]
  change at2 (paramCoursePR termWeightStep) a Z=_
  rw [paramCourseExact];rfl
private theorem litNe (a b:Nat)(h:a≠b):(lit a:M)≠lit b:=fun e=>h (litInjective a b e)
private theorem weightLitNZ (a:Nat)(h:a≠0):(lit a:M)≠Z:=litNe a 0 h

theorem weightVar (x:M):termWeight (pairN Z x)=O:=by
  rw [termWeightRow];unfold termWeightStep
  rw [chooseE,rowPK,condZ,constE];rfl
theorem weightZero :termWeight (pairN (lit 1) (Z:M))=O:=by
  rw [termWeightRow];unfold termWeightStep
  rw [chooseE,rowPK,condNZ (weightLitNZ 1 (by decide)),eqIfE',rowPK,constE,ite_eq_left rfl];rfl
theorem weightSucc (a:M):termWeight (pairN (lit 2) a)=S (termWeight a):=by
  rw [termWeightRow];unfold termWeightStep
  rw [chooseE,rowPK,condNZ (weightLitNZ 2 (by decide)),eqIfE',rowPK,constE,ite_eq_right (litNe 2 1 (by decide)),
      eqIfE',rowPK,constE,ite_eq_left rfl,incE,paramLookA _ _ _ _ (weightLitNZ 2 (by decide))]
  change S (at2 (paramCoursePR termWeightStep) a Z)=S (termWeight a)
  congr 1
  unfold termWeight termWeightPR at1;rw [twoE,Equations.proj,Equations.zero];rfl

theorem weightBinary (a b:M)(k:Nat)(hk:k=3∨k=4):termWeight (pairN (lit k) (pairN a b))=S (termWeight a⊕ₚtermWeight b):=by
  rw [termWeightRow];unfold termWeightStep
  rcases hk with rfl|rfl
  · rw [chooseE,rowPK,condNZ (weightLitNZ 3 (by decide)),eqIfE',rowPK,constE,ite_eq_right (litNe 3 1 (by decide)),
      eqIfE',rowPK,constE,ite_eq_right (litNe 3 2 (by decide)),eqIfE',rowPK,constE,ite_eq_left rfl,incE,addE,
      paramLookL _ _ _ _ _ (weightLitNZ 3 (by decide)),paramLookR _ _ _ _ _ (weightLitNZ 3 (by decide))]
    unfold termWeight termWeightPR at1;simp only [twoE,Equations.proj,Equations.zero];rfl
  · rw [chooseE,rowPK,condNZ (weightLitNZ 4 (by decide)),eqIfE',rowPK,constE,ite_eq_right (litNe 4 1 (by decide)),
      eqIfE',rowPK,constE,ite_eq_right (litNe 4 2 (by decide)),eqIfE',rowPK,constE,ite_eq_right (litNe 4 3 (by decide)),
      eqIfE',rowPK,constE,ite_eq_left rfl,incE,addE,paramLookL _ _ _ _ _ (weightLitNZ 4 (by decide)),paramLookR _ _ _ _ _ (weightLitNZ 4 (by decide))]
    unfold termWeight termWeightPR at1;simp only [twoE,Equations.proj,Equations.zero];rfl

private theorem pairSum (a b:M):a⊕ₚb≤ₚpairN a b:=leTrans (triSelf _) (leParts _ _)
private theorem binaryRaw (a b:M)(k:Nat)(hk:k=3∨k=4):S (S (S (a⊕ₚb)))≤ₚpairN (lit k) (pairN a b):=by
  have d:=leAddLeft (lit 3:M) (pairSum a b)
  change S (S (S Z))⊕ₚ(a⊕ₚb)≤ₚS (S (S Z))⊕ₚpairN a b at d
  simp only [addSucc,addZero] at d
  have t:lit 3⊕ₚpairN a b≤ₚpairN (lit k) (pairN a b):=by
    rcases hk with rfl|rfl
    · exact pairSum _ _
    · exact leTrans (leAddRight (leStep (lit 3:M)) _) (pairSum _ _)
  change S (S (S Z))⊕ₚpairN a b≤ₚ_ at t
  simp only [addSucc,addZero] at t
  exact leTrans d t

/-- Each actual valid raw term has positive weight no greater than its
raw numerical code plus one. The proof is literal strong QF induction
on this original code, in every PRA model. -/
theorem weightBounds :∀ n:M,at1 termHeightPR n≠Z→O≤ₚtermWeight n∧termWeight n≤ₚS n:=by
  apply strongQF (fun n:M=>at1 termHeightPR n≠Z→O≤ₚtermWeight n∧termWeight n≤ₚS n) (by unfold termWeight LEq;pra_matrix)
  intro n ih hv
  let k:=F n;let a:=G n;let b:=F a;let c:=G a
  have hp:pairN k a=n:=decodePair _
  have hd:pairN b c=a:=decodePair _
  by_cases h0:k=Z
  · rw [←hp,h0,weightVar];exact ⟨leR _,leSucc (leZ _)⟩
  by_cases h1:k=lit 1
  · have az:a=Z:=by
      by_cases e:a=Z;exact e;rw [←hp,h1,termZeroOther _ e] at hv;exact False.elim (hv rfl)
    rw [←hp,h1,az,weightZero];exact ⟨leR _,leSucc (leZ _)⟩
  by_cases h2:k=lit 2
  · have ha:a<ₚn:=by rw [←hp];exact rightStrict _ _ h0
    rw [←hp,h2,termSucc] at hv
    obtain ⟨pos,bd⟩:=ih a ha ((uPos _).mp hv)
    rw [←hp,h2,weightSucc]
    exact ⟨leSucc (leZ _),leSucc (leTrans bd (by rw [←hp,h2] at ha;exact ha))⟩
  by_cases h3:k=lit 3
  · have hb:b<ₚn:=by rw [←hp,←hd];exact leTrans (leSucc (fstSmall _ _)) (rightStrict _ _ h0)
    have hc:c<ₚn:=by rw [←hp,←hd];exact leTrans (leSucc (sndSmall _ _)) (rightStrict _ _ h0)
    rw [←hp,h3,←hd,termBinary _ _ 3 (.inl rfl)] at hv
    obtain ⟨vb,vc⟩:=(bPos _ _).mp hv
    have wb:=(ih b hb vb).2
    have wc:=(ih c hc vc).2
    rw [←hp,h3,←hd,weightBinary _ _ 3 (.inl rfl)]
    refine ⟨leSucc (leZ _),?_⟩
    have sum:=leTrans (leAddRight wb _) (leAddLeft _ wc)
    apply leTrans (leSucc sum)
    rw [addSucc,addS]
    exact leTrans (binaryRaw b c 3 (.inl rfl)) (leStep _)
  by_cases h4:k=lit 4
  · have hb:b<ₚn:=by rw [←hp,←hd];exact leTrans (leSucc (fstSmall _ _)) (rightStrict _ _ h0)
    have hc:c<ₚn:=by rw [←hp,←hd];exact leTrans (leSucc (sndSmall _ _)) (rightStrict _ _ h0)
    rw [←hp,h4,←hd,termBinary _ _ 4 (.inr rfl)] at hv
    obtain ⟨vb,vc⟩:=(bPos _ _).mp hv
    have wb:=(ih b hb vb).2
    have wc:=(ih c hc vc).2
    rw [←hp,h4,←hd,weightBinary _ _ 4 (.inr rfl)]
    refine ⟨leSucc (leZ _),?_⟩
    have sum:=leTrans (leAddRight wb _) (leAddLeft _ wc)
    apply leTrans (leSucc sum)
    rw [addSucc,addS]
    exact leTrans (binaryRaw b c 4 (.inr rfl)) (leStep _)
  exact False.elim (hv (hp ▸ termOther k a h0 h1 h2 h3 h4))

theorem weightPositive (n:M)(h:at1 termHeightPR n≠Z):O≤ₚtermWeight n:=(weightBounds n h).1
theorem weightRawBound (n:M)(h:at1 termHeightPR n≠Z):termWeight n≤ₚS n:=(weightBounds n h).2

theorem weightCanonicalBound (t D:M)(h:VTerm t)(hb:t≤ₚD):termWeight (G t)≤ₚS D:=by
  have v:=((vTermIff t).mp h).2
  have le:G t≤ₚt:=by have e:=sndSmall (F t) (G t);rw [decodePair] at e;exact e
  exact leTrans (weightRawBound _ v) (leSucc (leTrans le hb))
#print axioms weightBounds
#print axioms weightCanonicalBound
end PALogic.Spec.PA.NumericSyntax.Model

import OrdinalAnalysisAdaptersPAClockReflection436.CutOrientation
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 5000000
set_option linter.unusedSimpArgs false
namespace PALogic.Spec.PA.Signed.Preproof
open Aperture.Bridge Aperture.Code Aperture.PRA Aperture.PRA.Packed
open Aperture.PRA.Packed.Course Aperture.PRA.Packed.Course.ParamRow
open PALogic.Spec.PA.NumericSyntax PALogic.Spec.PA.NumericSyntax.Model PALogic.Spec.PA.Signed
open scoped Aperture.PRA.Packed
variable {M:Type}[Ops M][Model M]
attribute [local instance] Classical.propDecidable
attribute [local irreducible] logicalSizePR
theorem logicalSizeNoncompound (a:M)(h3:F a≠lit 3)(h4:F a≠lit 4)(h5:F a≠lit 5):
    at1 logicalSizePR a=O := by
  unfold logicalSizePR at1
  rw [twoE,Equations.proj,Equations.zero]
  change at2 (paramCoursePR logicalSizeStep) a Z=O
  rw [paramCourseExact]
  unfold logicalSizeStep at3 pK
  simp only [eqIfE',oneE,fE,pI,Equations.proj,constE]
  change (if F a=lit 3 then _ else if F a=lit 4 then _ else if F a=lit 5 then _ else (O:M))=O
  rw [ite_eq_right h3,ite_eq_right h4,ite_eq_right h5]

noncomputable def orientedFormula (A:M):M:=if swapCut A then flipM A else A
theorem orientedValid (A:M)(h:signedValid A):signedValid (orientedFormula A) := by
  unfold orientedFormula
  by_cases t:swapCut A
  · rw [ite_eq_left t];exact flipValid _ h
  · rwa [ite_eq_right t]
theorem orientedRank (A:M)(h:signedValid A):cutRank (orientedFormula A)=cutRank A := by
  unfold orientedFormula
  by_cases t:swapCut A
  · rw [ite_eq_left t,cutRankFlip _ h]
  · rw [ite_eq_right t]

def orientedShape (A:M):Prop :=
  viewTag (orientedFormula A) Z=lit 2∨viewTag (orientedFormula A) Z=lit 4∨viewTag (orientedFormula A) Z=lit 5
private theorem litNe (a b:Nat)(h:a≠b):(lit a:M)≠lit b:=fun q=>h (litInjective _ _ q)
theorem orientedImpPos (a b:M):orientedShape (rawPos (pairN (lit 3) (pairN a b))) := by
  unfold orientedShape orientedFormula
  have t:viewTag (rawPos (pairN (lit 3) (pairN a b))) Z=lit 2:=by simp only [viewTag,principalImpPos,pv,fstPair]
  have h:¬swapCut (rawPos (pairN (lit 3) (pairN a b))):=by rw [swapCutExact,t];exact fun q=>q.elim (litNe 2 1 (by decide)) (litNe 2 3 (by decide))
  rw [ite_eq_right h,t];exact .inl rfl
theorem orientedImpNeg (a b:M):orientedShape (rawNeg (pairN (lit 3) (pairN a b))) := by
  unfold orientedShape orientedFormula
  have h:swapCut (rawNeg (pairN (lit 3) (pairN a b))):=by rw [swapCutExact];exact .inl (by simp only [viewTag,principalImpNeg,pv,fstPair];rfl)
  rw [ite_eq_left h,flipNeg]
  exact .inl (by simp only [viewTag,principalImpPos,pv,fstPair])
theorem orientedNegPos (a:M):orientedShape (rawPos (pairN (lit 4) a)) := by
  unfold orientedShape orientedFormula
  have t:viewTag (rawPos (pairN (lit 4) a)) Z=lit 5:=by simp only [viewTag,principalNegPos,pv,fstPair]
  have h:¬swapCut (rawPos (pairN (lit 4) a)):=by rw [swapCutExact,t];exact fun q=>q.elim (litNe 5 1 (by decide)) (litNe 5 3 (by decide))
  rw [ite_eq_right h,t];exact .inr (.inr rfl)
theorem orientedNegNeg (a:M):orientedShape (rawNeg (pairN (lit 4) a)) := by
  unfold orientedShape orientedFormula
  have t:viewTag (rawNeg (pairN (lit 4) a)) Z=lit 5:=by simp only [viewTag,principalNegNeg,pv,fstPair]
  have h:¬swapCut (rawNeg (pairN (lit 4) a)):=by rw [swapCutExact,t];exact fun q=>q.elim (litNe 5 1 (by decide)) (litNe 5 3 (by decide))
  rw [ite_eq_right h,t];exact .inr (.inr rfl)
theorem orientedAllPos (x a:M):orientedShape (rawPos (pairN (lit 5) (pairN x a))) := by
  unfold orientedShape orientedFormula
  have h:swapCut (rawPos (pairN (lit 5) (pairN x a))):=by rw [swapCutExact];exact .inr (by simp only [viewTag,principalAllPos,pv,fstPair])
  rw [ite_eq_left h,flipPos]
  exact .inr (.inl (by simp only [viewTag,principalAllNeg,pv,fstPair]))
theorem orientedAllNeg (x a:M):orientedShape (rawNeg (pairN (lit 5) (pairN x a))) := by
  unfold orientedShape orientedFormula
  have t:viewTag (rawNeg (pairN (lit 5) (pairN x a))) Z=lit 4:=by simp only [viewTag,principalAllNeg,pv,fstPair]
  have h:¬swapCut (rawNeg (pairN (lit 5) (pairN x a))):=by rw [swapCutExact,t];exact fun q=>q.elim (litNe 4 1 (by decide)) (litNe 4 3 (by decide))
  rw [ite_eq_right h,t];exact .inr (.inl rfl)

/-- Every valid nonzero cut degree has an exposed logical constructor;
orientation sends it to a disjunctive, existential or flip R rule. -/
theorem orientedTag (A:M)(v:signedValid A)(high:cutRank A≠Z):orientedShape A := by
  have shape (a:M)(hh:at1 logicalSizePR a≠O): F a=lit 3∨F a=lit 4∨F a=lit 5 := by
    by_cases h3:F a=lit 3
    · exact .inl h3
    by_cases h4:F a=lit 4
    · exact .inr (.inl h4)
    by_cases h5:F a=lit 5
    · exact .inr (.inr h5)
    · exact False.elim (hh (logicalSizeNoncompound a h3 h4 h5))
  rcases (signedValidExact A).mp v with ⟨sg,_⟩|t|t
  · let a:=G A
    have e:pairN (F a) (pairN (F (G a)) (G (G a)))=a:=by rw [decodePair,decodePair]
    rcases sg with z|o
    · have ep:rawPos a=A:=by rw [rawPos,show a=G A from rfl,←z,decodePair]
      rw [←ep,cutRankPos] at high
      rw [←ep]
      have hsize:at1 logicalSizePR a≠O:=fun q=>high (by rw [q]; exact predS Z)
      rcases shape a hsize with imp|neg|all
      · nth_rewrite 1 [←e];rw [imp];exact orientedImpPos _ _
      · have e':pairN (lit 4) (G a)=a:=by rw [←neg,decodePair]
        nth_rewrite 1 [←e'];exact orientedNegPos _
      · nth_rewrite 1 [←e];rw [all];exact orientedAllPos _ _
    · have ep:rawNeg a=A:=by rw [rawNeg,show a=G A from rfl,←o,decodePair]
      rw [←ep,cutRankNeg] at high
      rw [←ep]
      have hsize:at1 logicalSizePR a≠O:=fun q=>high (by rw [q]; exact predS Z)
      rcases shape a hsize with imp|neg|all
      · nth_rewrite 1 [←e];rw [imp];exact orientedImpNeg _ _
      · have e':pairN (lit 4) (G a)=a:=by rw [←neg,decodePair]
        nth_rewrite 1 [←e'];exact orientedNegNeg _
      · nth_rewrite 1 [←e];rw [all];exact orientedAllNeg _ _
  · have e:pairN (lit 2) (G A)=A := by rw [←t,decodePair]
    rw [←e,cutRankResource _ _ (leR _)] at high
    exact False.elim (high rfl)
  · have e:pairN (lit 3) (G A)=A := by rw [←t,decodePair]
    rw [←e,cutRankResource _ _ (show (lit 2:M)≤ₚlit 3 from leStep _)] at high
    exact False.elim (high rfl)
#print axioms orientedRank
#print axioms orientedTag
end PALogic.Spec.PA.Signed.Preproof

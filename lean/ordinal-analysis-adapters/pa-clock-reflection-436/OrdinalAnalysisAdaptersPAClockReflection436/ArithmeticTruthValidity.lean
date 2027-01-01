import OrdinalAnalysisAdaptersPAClockReflection436.ArithmeticTruthCode
import OrdinalAnalysisAdaptersPAClockReflection436.SignedPrincipal
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 6000000
set_option linter.unusedSimpArgs false
namespace PALogic.Spec.PA.Signed.Arithmetic
open Aperture.Bridge Aperture.Code Aperture.PRA Aperture.PRA.Packed
open PALogic.Spec.PA.Signed PALogic.Spec.PA.Signed.Identity PALogic.Spec.PA.NumericSyntax PALogic.Spec.PA.NumericSyntax.Model
open scoped Aperture.PRA.Packed
variable {M:Type} [Ops M] [Model M]
attribute [local instance] Classical.propDecidable
attribute [local irreducible] qfTruthPR
/-- The actual course has only the three designated result flags, on
all numerical input codes, not just external standard formulas. -/
theorem qfTruthBit (e:M):∀p:M,qfTruth p e=Z∨qfTruth p e=O∨qfTruth p e=lit 2:=by
  apply strongQF (fun p:M=>qfTruth p e=Z∨qfTruth p e=O∨qfTruth p e=lit 2) (by unfold qfTruth;pra_matrix)
  intro p ih
  let k:=F p;let a:=G p;let b:=F a;let c:=G a
  have hp:pairN k a=p:=decodePair _
  have ha:pairN b c=a:=decodePair _
  by_cases h0:k=Z
  · rw [←hp,h0,←ha,show (Z:M)=lit 0 from rfl,qfAtom 0 (.inl rfl)]
    split
    · exact .inr (.inl rfl)
    · exact .inr (.inr rfl)
  by_cases h1:k=O
  · rw [←hp,h1,←ha,show (O:M)=lit 1 from rfl,qfAtom 1 (.inr rfl)]
    split
    · exact .inr (.inl rfl)
    · exact .inr (.inr rfl)
  by_cases h3:k=lit 3
  · have hb:b<ₚp:=by rw [←hp,←ha];exact leTrans (leSucc (fstSmall _ _)) (rightStrict _ _ h0)
    have hc:c<ₚp:=by rw [←hp,←ha];exact leTrans (leSucc (sndSmall _ _)) (rightStrict _ _ h0)
    rw [←hp,h3,←ha,qfImp]
    split
    · exact .inl rfl
    · split
      · exact .inl rfl
      · split
        · exact .inr (.inl rfl)
        · exact ih c hc
  by_cases h4:k=lit 4
  · rw [←hp,h4,qfNeg];split
    · exact .inr (.inr rfl)
    · split
      · exact .inr (.inl rfl)
      · exact .inl rfl
  rw [←hp,qfOther k a e h0 h1 h3 h4];exact .inl rfl

/-- Arithmetic truth of the actual signed raw formula. -/
def signedTruth (s e:M):Prop:=(F s=Z∧qfTruth (G s) e=O)∨(F s=O∧qfTruth (G s) e=lit 2)
def signedTruthPR :PR 2:=
  let s:=PR.proj (0:Fin 2)
  let q:=two qfTruthPR (one second s) (.proj 1)
  eqIf (one first s) .zero (eqIf q (constant 1) (constant 1) .zero)
    (eqIf (one first s) (constant 1) (eqIf q (constant 2) (constant 1) .zero) .zero)

theorem signedTruthExact (s e:M):at2 signedTruthPR s e=O↔signedTruth s e:=by
  unfold at2 signedTruthPR
  simp only [eqIfE',oneE,twoE,Equations.proj,fE,gE,constE,Equations.zero]
  change (if F s=Z then if qfTruth (G s) e=O then O else Z else if F s=O then if qfTruth (G s) e=lit 2 then O else Z else Z)=O↔_
  unfold signedTruth
  by_cases h:F s=Z
  · rw [h];simp [show (Z:M)≠O from fun z=>Equations.nz _ z.symm]
  · by_cases H:F s=O
    · rw [H];simp [show (O:M)≠Z from Equations.nz _ ,show (Z:M)≠O from fun z=>Equations.nz _ z.symm]
    · simp [h,H,show (Z:M)≠O from fun z=>Equations.nz _ z.symm]

theorem signedPos (a e:M):signedTruth (rawPos a) e↔qfTruth a e=O:=by unfold signedTruth rawPos;rw [fstPair,sndPair];simp [show (Z:M)≠O from fun z=>Equations.nz _ z.symm]
theorem signedNeg (a e:M):signedTruth (rawNeg a) e↔qfTruth a e=lit 2:=by unfold signedTruth rawNeg;rw [fstPair,sndPair];simp [show (O:M)≠Z from Equations.nz _]

theorem trueImpChildren (a b e:M)(h:qfTruth (pairN (lit 3) (pairN a b)) e=O):signedTruth (rawNeg a) e∨signedTruth (rawPos b) e:=by
  rw [qfImp] at h
  rw [signedNeg,signedPos]
  split at h
  · exact False.elim (Equations.nz _ h.symm)
  · split at h
    · exact False.elim (Equations.nz _ h.symm)
    · split at h
      · exact .inl (by assumption)
      · exact .inr h

theorem falseImpChildren (a b e:M)(h:qfTruth (pairN (lit 3) (pairN a b)) e=lit 2):signedTruth (rawPos a) e∧signedTruth (rawNeg b) e:=by
  rw [qfImp] at h
  rw [signedPos,signedNeg]
  have nz2:(Z:M)≠lit 2:=fun ex=>by have t:=litInjective 0 2 ex;contradiction
  have no2:(O:M)≠lit 2:=fun ex=>by have t:=litInjective 1 2 ex;contradiction
  by_cases z:qfTruth a e=Z
  · rw [ite_eq_left z] at h;exact False.elim (nz2 h)
  · rw [ite_eq_right z] at h
    by_cases y:qfTruth b e=Z
    · rw [ite_eq_left y] at h;exact False.elim (nz2 h)
    · rw [ite_eq_right y] at h
      by_cases t:qfTruth a e=lit 2
      · rw [ite_eq_left t] at h;exact False.elim (no2 h)
      · rw [ite_eq_right t] at h;exact ⟨((qfTruthBit e a).resolve_left z).resolve_right t,h⟩

theorem trueNegChild (a e:M)(h:qfTruth (pairN (lit 4) a) e=O):signedTruth (rawNeg a) e:=by
  rw [qfNeg] at h;rw [signedNeg]
  split at h
  · exact False.elim (by have t:=litInjective 2 1 h;contradiction)
  · split at h
    · assumption
    · exact False.elim (Equations.nz _ h.symm)

theorem falseNegChild (a e:M)(h:qfTruth (pairN (lit 4) a) e=lit 2):signedTruth (rawPos a) e:=by
  rw [qfNeg] at h;rw [signedPos]
  split at h
  · assumption
  · split at h
    · exact False.elim (by have t:=litInjective 1 2 h;contradiction)
    · exact False.elim (by have t:=litInjective 0 2 h;contradiction)
#print axioms qfTruthBit
#print axioms signedTruthExact
#print axioms falseImpChildren
end PALogic.Spec.PA.Signed.Arithmetic

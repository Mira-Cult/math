import OrdinalAnalysisAdaptersPAClockReflection436.PairedIdentityRank
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 6000000
set_option linter.unusedSimpArgs false
namespace PALogic.Spec.PA.Signed.PairedIdentity
open Aperture.Bridge Aperture.Code Aperture.PRA Aperture.PRA.Packed
open PALogic.Spec.PA.Signed PALogic.Spec.PA.Signed.Identity PALogic.Spec.PA.NumericSyntax PALogic.Spec.PA.NumericSyntax.Model
open PALogic.Spec.PA.Certificate.NumericalCheck.Model
open scoped Aperture.PRA.Packed
variable {M:Type} [Ops M] [Model M]
attribute [local instance] Classical.propDecidable
attribute [local irreducible] principalPR

/-- Exact synchronized implication step, including sign swap on the
left branch; both actual original proof rules are used. -/
theorem pairedImpStep (p i a b c d:M)(h:sequentValid p)(ph:phM p=O)
    (hp:plusM p=impN a b)(hn:minusM p=impN c d):
    pairNext p i=(if i=Z then pairNodeM Z c a (consN (rawPos c) (seqM p)) Z else pairNodeM Z b d (consN (rawNeg d) (seqM p)) Z)∧
    sequentValid (pairNext p i):=by
  have er:pairRule p i=pv 1 (rawPos c) (rawNeg d):=by rw [pairRuleNeg p i ph,hn,principalImpNeg]
  have rp:principalM (rawPos (plusM p)) (replyM p)=pv 2 (rawNeg a) (rawPos b):=by rw [hp,principalImpPos]
  have nz:F (pairRule p i)≠Z:=by rw [er,pv,fstPair];exact Equations.nz _
  refine ⟨?_,?_⟩
  · rw [pairNextNeg p i ph nz,er,rp]
    simp only [pv,fstPair,sndPair,show (lit 1:M)=O from rfl,ite_true]
    by_cases hi:i=Z
    · simp only [hi,ite_true,rawPos,rawNeg,fstPair,sndPair]
    · simp only [hi,ite_false,rawPos,rawNeg,fstPair,sndPair,ite_eq_right (show (O:M)≠Z from Equations.nz _)]
  · apply negativeSequent p i h ph nz
    · intro _;rw [rp,pv,fstPair]
    · dsimp only;rw [er,rp];simp only [pv,fstPair,sndPair,show (lit 1:M)=O from rfl,ite_true]
      by_cases hi:i=Z
      · simp only [hi,ite_true];exact .inl ⟨fstPair _ _,fstPair _ _⟩
      · simp only [hi,ite_false];exact .inr ⟨fstPair _ _,fstPair _ _⟩

/-- Exact synchronized negation step. -/
theorem pairedNegStep (p i a b:M)(h:sequentValid p)(ph:phM p=O)
    (hp:plusM p=negN a)(hn:minusM p=negN b):
    pairNext p i=pairNodeM Z b a (consN (rawPos b) (seqM p)) Z∧sequentValid (pairNext p i):=by
  have er:pairRule p i=pv 5 (rawPos b) Z:=by rw [pairRuleNeg p i ph,hn,principalNegNeg]
  have rp:principalM (rawPos (plusM p)) (replyM p)=pv 5 (rawNeg a) Z:=by rw [hp,principalNegPos]
  have nt:(lit 5:M)≠O:=fun e=>by have t:=litInjective 5 1 e;contradiction
  have nz:F (pairRule p i)≠Z:=by rw [er,pv,fstPair];exact fun e=>by have t:=litInjective 5 0 e;contradiction
  refine ⟨?_,?_⟩
  · rw [pairNextNeg p i ph nz,er,rp]
    simp only [pv,fstPair,sndPair,nt,ite_false,rawPos,rawNeg,ite_true]
  · apply negativeSequent p i h ph nz
    · intro e;rw [er,pv,fstPair] at e;exact False.elim (nt e)
    · dsimp only;rw [er,rp];simp only [pv,fstPair,sndPair,nt,ite_false];exact .inl ⟨fstPair _ _,fstPair _ _⟩

/-- Exact synchronized universal step at the recorded common numeral. -/
theorem pairedAllStep (p i x a b:M)(h:sequentValid p)(ph:phM p=O)
    (hp:plusM p=allN x a)(hn:minusM p=allN x b):
    pairNext p i=pairNodeM Z (instRaw x a (replyM p)) (instRaw x b (replyM p))
      (consN (rawNeg (instRaw x b (replyM p))) (seqM p)) Z∧sequentValid (pairNext p i):=by
  have er:pairRule p i=pv 4 (rawNeg (instRaw x b (replyM p))) Z:=by rw [pairRuleNeg p i ph,hn,principalAllNeg]
  have rp:principalM (rawPos (plusM p)) (replyM p)=pv 3 (rawPos (instRaw x a (replyM p))) Z:=by rw [hp,principalAllPos]
  have nt:(lit 4:M)≠O:=fun e=>by have t:=litInjective 4 1 e;contradiction
  have nz:F (pairRule p i)≠Z:=by rw [er,pv,fstPair];exact fun e=>by have t:=litInjective 4 0 e;contradiction
  refine ⟨?_,?_⟩
  · rw [pairNextNeg p i ph nz,er,rp]
    simp only [pv,fstPair,sndPair,nt,ite_false,rawPos,rawNeg,ite_eq_right (show (O:M)≠Z from Equations.nz _)]
  · apply negativeSequent p i h ph nz
    · intro e;rw [er,pv,fstPair] at e;exact False.elim (nt e)
    · dsimp only;rw [er,rp];simp only [pv,fstPair,sndPair,nt,ite_false];exact .inr ⟨fstPair _ _,fstPair _ _⟩
#print axioms pairedImpStep
#print axioms pairedNegStep
#print axioms pairedAllStep
end PALogic.Spec.PA.Signed.PairedIdentity

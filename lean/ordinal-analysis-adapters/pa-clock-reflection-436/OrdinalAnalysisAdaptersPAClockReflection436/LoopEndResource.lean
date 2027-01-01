import OrdinalAnalysisAdaptersPAClockReflection436.UnifiedSourceLoop
import OrdinalAnalysisAdaptersPAClockReflection436.ResourceMembers
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 5000000
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
namespace PALogic.Spec.PA.Signed.Preproof.FullSource
open Aperture.Bridge Aperture.Code Aperture.PRA Aperture.PRA.Packed
open PALogic.Spec.PA.Signed PALogic.Spec.PA.Signed.Preproof
open Aperture.PRA.LiteralDiagonal.Model Aperture.PRA.LiteralDiagonal.StepDown
open Aperture.PRA.LiteralDiagonal.StepDown.SmallRank
open BeeperPA.Ordinal.Coding.Model OrdinalProperties.Goodstein.Model
open scoped Aperture.PRA.Packed
attribute [local instance] Classical.propDecidable
variable {M:Type}[Ops M][Model M]
private theorem nL (a b:Nat)(h:a≠b):(lit a:M)≠lit b:=fun e=>h (litInjective a b e)
private theorem capPos (a w:M):resourceBound (consN (rawPos a) w)=resourceBound w:=by
  rw [resourceCons,rawPos,fstPair,ite_eq_right (show (Z:M)≠lit 3 from nL 0 3 (by decide))]
private theorem capNeg (a w:M):resourceBound (consN (rawNeg a) w)=resourceBound w:=by
  rw [resourceCons,rawNeg,fstPair,ite_eq_right (show (O:M)≠lit 3 from nL 1 3 (by decide))]

private theorem capEither (a b w i:M):resourceBound (consN (if i=Z then rawPos a else rawNeg b) w)=resourceBound w:=by
  by_cases z:i=Z
  · rw [ite_eq_left z];exact capPos _ _
  · rw [ite_eq_right z];exact capNeg _ _
private theorem capEqual (u v:M)(h:u=v):resourceBound u=resourceBound v:=congrArg resourceBound h
private theorem capNegEqual (u w a:M)(h:u=consN (rawNeg a) w):resourceBound u=resourceBound w:=
  (capEqual u _ h).trans (capNeg a w)
private theorem capEitherEqual (u w a b i:M)(h:u=consN (if i=Z then rawPos a else rawNeg b) w):resourceBound u=resourceBound w:=
  (capEqual u _ h).trans (capEither a b w i)

open Induction in
private theorem loopRoundCap (x a n w i:M):
    resourceBound (Induction.endM (nextM (Induction.nodeM Z x a n w) i))=resourceBound (Induction.endM (Induction.nodeM Z x a n w)):=by
  rcases casesZS n with z|⟨u,e⟩
  · subst n;exact capEqual _ _ (ProperLoop.loopZeroRule x a w i).2
  · subst n
    have h:flipM (predLit x a u)=rawPos (instRaw x a u):=flipOne _
    have ee:=(ProperLoop.loopSuccRule x a u w i).2
    rw [h] at ee
    exact capEitherEqual _ _ (instRaw x a u) (instRaw x a u) i ee

open Induction in
private theorem witnessRoundCap (x a n w i:M)(ha:at1 PALogic.Spec.PA.NumericSyntax.formHeightPR a≠Z)(hs:member (stepLit x a) w):
    resourceBound (Induction.endM (nextM (Induction.nodeM O x a n w) i))=resourceBound (Induction.endM (Induction.nodeM O x a n w)):=by
  exact capNegEqual _ _ _ (ProperLoop.witnessRule x a n w i ha hs).2.2.2

open Induction in
private theorem conjRoundCap (x a n w i:M)(hc:member (conjLit x a n) w):
    resourceBound (Induction.endM (nextM (Induction.nodeM (lit 2) x a n w) i))=resourceBound (Induction.endM (Induction.nodeM (lit 2) x a n w)):=by
  exact capEitherEqual _ _ (instRaw x a n) (instRaw x a (S n)) i (ProperLoop.conjRule x a n w i hc).2.2.2

open Induction in
theorem loopEndCap (p i d:M)(h:ProperLoop.SourceGuard p d):
    resourceBound (Induction.endM (nextM p i))=resourceBound (Induction.endM p):=by
  have live:=h.1.2.1
  cases h.1.1 with
  | loop x a n w ha hb hs=>exact loopRoundCap x a n w i
  | witness x a n w ha hp hq hs=>exact witnessRoundCap x a n w i ha hs
  | conj x a n w ha hp hq hc=>exact conjRoundCap x a n w i hc
  | identity q hv=>
    rw [show modeM (pairN (lit 3) q)=lit 3 from fstPair _ _] at live
    exact False.elim (notLT _ live)

#print axioms loopEndCap
end PALogic.Spec.PA.Signed.Preproof.FullSource

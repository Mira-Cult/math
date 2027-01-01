import OrdinalAnalysisAdaptersPAClockReflection436.DynamicHardyReceipt
import OrdinalAnalysisAdaptersPAClockReflection436.PreproofGuard
import OrdinalAnalysisAdaptersPAModel436.NumeralArithmeticProof
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 8000000
namespace Aperture.PRA.LiteralDiagonal.StepDown.Dynamic
open Aperture.Bridge Aperture.Code Aperture.PRA Aperture.PRA.Packed
open Aperture.PRA.Packed.Rows Aperture.PRA.Packed.Course
open Aperture.PRA.LiteralDiagonal.Model
open PALogic.Spec.PA.Certificate.NumericalCheck.Model
open BeeperPA.Ordinal.Coding.Model OrdinalProperties.Goodstein.Model
open scoped Aperture.PRA.Packed
variable {M:Type} [Ops M] [Model M]
attribute [local instance] Classical.propDecidable

abbrev unitExp : M:=consN Z Z
abbrev zeroRun (k c:M):M:=pairN (copiesM k Z Z) c
abbrev omegaRun (k c:M):M:=pairN (copiesM k (unitExp:M) Z) c
abbrev val (s:M):M:=G s
abbrev pow3 (j:M):M:=at1 PALogic.Spec.PA.Signed.Preproof.power3PR j
abbrev mulM (a b:M):M:=at2 PALogic.Spec.PA.NumericSyntax.mulPR a b
theorem mulMZero (b:M):mulM Z b=Z:=modelMulLeftZero _
theorem mulMSucc (a b:M):mulM (S a) b=mulM a b⊕ₚb:=modelMulLeftSucc _ _

private theorem copiesNonzero (k a:M)(h:k≠Z):copiesM k a Z≠Z:=by
  rcases casesZS k with z|⟨j,z⟩
  · exact False.elim (h z)
  · rw [z,copiesSucc];exact Equations.nz _
private theorem copiesIsZero (k a:M)(h:copiesM k a Z=Z):k=Z:=by
  by_contra nz;exact copiesNonzero _ _ nz h

theorem runStateAfterMove (t s:M):runState (S t) s=runState t (at1 movePR s):=by
  apply Model.induction (fun t:M=>runState (S t) s=runState t (at1 movePR s)) (by unfold runState;pra_matrix)
  · rw [runStateSucc,runStateZero,runStateZero]
  · intro i ih;rw [runStateSucc,ih,runStateSucc]

theorem runStateEmpty (t c:M):runState t (pairN Z c)=pairN Z c:=by
  apply Model.induction (fun t:M=>runState t (pairN Z c)=pairN Z c) (by unfold runState;pra_matrix)
  · rw [runStateZero]
  · intro i ih;rw [runStateSucc,ih,moveEmptyModel _ (fstPair _ _)]

/-- A stack of k zero exponents charges exactly k numerical ticks,
not just a bound via ordinal comparison. -/
theorem zeroRunInvariant (k c:M):∀ t:M,
    F (runState t (zeroRun k c))=copiesM (k⊖ₚt) Z Z∧
    G (runState t (zeroRun k c))⊕ₚ(k⊖ₚt)=c⊕ₚk:=by
  apply Model.induction (fun t:M=> F (runState t (zeroRun k c))=copiesM (k⊖ₚt) Z Z∧
    G (runState t (zeroRun k c))⊕ₚ(k⊖ₚt)=c⊕ₚk) (by unfold runState;pra_matrix)
  · rw [runStateZero,subZ,fstPair,sndPair];exact ⟨rfl,rfl⟩
  · intro i ih
    let s:=runState i (zeroRun k c)
    have se:pairN (copiesM (k⊖ₚi) Z Z) (G s)=s:=by rw [←ih.1];exact decodePair _
    rw [runStateSucc]
    change F (at1 movePR s)=copiesM (k⊖ₚS i) Z Z∧G (at1 movePR s)⊕ₚ(k⊖ₚS i)=c⊕ₚk
    rw [subS]
    rcases casesZS (k⊖ₚi) with z|⟨j,z⟩
    · have zs:F s=Z:=by rw [ih.1,z,copiesZero]
      rw [moveEmptyModel _ zs,z,predZ,copiesZero]
      exact ⟨zs,by simpa only [z] using ih.2⟩
    · rw [←se,z,copiesSucc,moveConsModel,ite_eq_left rfl,predS,fstPair,sndPair]
      exact ⟨rfl,by rw [addSucc,←addS,←z];exact ih.2⟩

theorem zeroRunValue (t k c:M)(h:F (runState t (zeroRun k c))=Z):
    G (runState t (zeroRun k c))=c⊕ₚk:=by
  have inv:=zeroRunInvariant k c t
  have z:k⊖ₚt=Z:=copiesIsZero _ _ (inv.1.symm.trans h)
  rw [z,addZ] at inv;exact inv.2

/-- One actual ω entry expands to c+1 zero entries. The resulting value
is exactly 2c+1 on every supplied terminating trace. -/
theorem omegaOneValue (t c:M)(h:F (runState t (omegaRun (S Z) c))=Z):
    G (runState t (omegaRun (S Z) c))=c⊕ₚS c:=by
  rcases casesZS t with z|⟨j,z⟩
  · rw [z,runStateZero,fstPair,copiesSucc] at h;exact False.elim (Equations.nz _ h)
  · have step:at1 movePR (omegaRun (S Z) c)=zeroRun (S c) c:=by
      unfold omegaRun zeroRun
      rw [copiesSucc,copiesZero,moveConsModel,ite_eq_right (show (unitExp:M)≠Z from Equations.nz _),succOneParam,fundOneParam,ite_eq_right (show (O:M)≠Z from Equations.nz _)]
    rw [z,runStateAfterMove,step] at h ⊢
    exact zeroRunValue _ _ _ h

theorem omegaAppend (j k c:M):omegaRun (j⊕ₚk) c=withTail (omegaRun j c) (copiesM k (unitExp:M) Z):=by
  unfold omegaRun;rw [withTailPair,appendCopiesSelf,addComm k j]

theorem omegaPrefixHalts (t m c j:M)(term:F (runState t (omegaRun m c))=Z)(hj:j≤ₚm):
    F (runState t (omegaRun j c))=Z:=by
  have e:j⊕ₚ(m⊖ₚj)=m:=invSub _ _ hj
  rw [←e,omegaAppend] at term
  exact prefixHalts _ _ _ term

theorem omegaPrefixStep (t m c j:M)(term:F (runState t (omegaRun m c))=Z)(hj:j<ₚm):
    G (runState t (omegaRun (S j) c))=G (runState t (omegaRun j c))⊕ₚS (G (runState t (omegaRun j c))) :=by
  have term':F (runState t (omegaRun (S j) c))=Z:=omegaPrefixHalts t m c _ term hj
  have e:j⊕ₚS Z=S j:=by rw [addS,addZ]
  rw [←e,omegaAppend] at term' ⊢
  have sp:=splitTerminal t (omegaRun j c) (copiesM (S Z) (unitExp:M) Z) term'
  dsimp only at sp
  rw [sp.2.2]
  have term'':F (runState (t⊖ₚstopTime t (omegaRun j c)) (omegaRun (S Z) (G (runState t (omegaRun j c)))))=Z:=by
    rw [sp.2.2] at term';exact term'
  exact omegaOneValue _ _ term''

theorem omegaPrefixGe (t m c j:M)(_term:F (runState t (omegaRun m c))=Z)(_hj:j≤ₚm):
    c≤ₚG (runState t (omegaRun j c)):=by
  have h:=valueGe t (omegaRun j c)
  rw [sndPair] at h
  exact h

/-- Each actual omega entry adds at least its initial base plus one.
The source stack prefix must really terminate within the same receipt. -/
theorem omegaLinearValue (t m c:M)(term:F (runState t (omegaRun m c))=Z):
    c⊕ₚmulM m (S c)≤ₚG (runState t (omegaRun m c)):=by
  have main:∀ j:M,j≤ₚm→c⊕ₚmulM j (S c)≤ₚG (runState t (omegaRun j c)):=by
    apply Model.induction (fun j:M=>j≤ₚm→c⊕ₚmulM j (S c)≤ₚG (runState t (omegaRun j c))) (by unfold LEq runState mulM;pra_matrix)
    · intro _;rw [mulMZero,addZ];exact omegaPrefixGe t m c Z term (leZ _)
    · intro j ih hj
      have prev:j≤ₚm:=leTrans (leStep j) hj
      have ge: c≤ₚG (runState t (omegaRun j c)):=omegaPrefixGe _ _ _ _ term prev
      rw [omegaPrefixStep t m c j term hj,mulMSucc,←addAssoc]
      exact leTrans (leAddRight (ih prev) _) (leAddLeft _ (leSucc ge))
  exact main m (leR _)

#print axioms zeroRunValue
#print axioms omegaOneValue
#print axioms omegaLinearValue
end Aperture.PRA.LiteralDiagonal.StepDown.Dynamic

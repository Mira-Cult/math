import OrdinalAnalysisAdaptersPAClockReflection436.MacroPrefixBounds
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 6000000
namespace PALogic.Spec.PA.Signed.MacroPrefix
open Aperture.Bridge Aperture.Code Aperture.PRA Aperture.PRA.Packed
open PALogic.Spec.PA.Signed PALogic.Spec.PA.Signed.Identity
open PALogic.Spec.PA.Certificate.NumericalCheck.Model
open scoped Aperture.PRA.Packed
variable {M:Type} [Ops M] [Model M]
attribute [local instance] Classical.propDecidable

theorem expandDisj (a b n i w:M):macroExpandM (rawPos (impN a b)) n i w=disjExtend (impN a b) w:=by
  unfold macroExpandM;rw [principalImpPos,pv];dsimp only;rw [fstPair,ite_eq_left rfl,sndPair,fstPair,sndPair,disjExtendImp]
theorem expandConj (a b n i w:M):macroExpandM (rawNeg (impN a b)) n i w=conjExtend (impN a b) w i:=by
  unfold macroExpandM;rw [principalImpNeg,pv];dsimp only;rw [fstPair,ite_eq_right (show (lit 1:M)≠lit 2 from fun e=>by have n:=litInjective 1 2 e;contradiction),ite_eq_left (show (lit 1:M)=O from rfl),sndPair,fstPair,sndPair,conjExtendImp]
  split <;> simp_all

theorem expandNegPos (a n i w:M):macroExpandM (rawPos (negN a)) n i w=negExtend (rawPos (negN a)) w:=by
  unfold macroExpandM;rw [principalNegPos,pv];dsimp only;rw [fstPair,ite_eq_right (show (lit 5:M)≠lit 2 from fun e=>by have n:=litInjective 5 2 e;contradiction),ite_eq_right (show (lit 5:M)≠O from fun e=>by have n:=litInjective 5 1 e;contradiction),sndPair,fstPair,negExtendPos]
theorem expandNegNeg (a n i w:M):macroExpandM (rawNeg (negN a)) n i w=negExtend (rawNeg (negN a)) w:=by
  unfold macroExpandM;rw [principalNegNeg,pv];dsimp only;rw [fstPair,ite_eq_right (show (lit 5:M)≠lit 2 from fun e=>by have n:=litInjective 5 2 e;contradiction),ite_eq_right (show (lit 5:M)≠O from fun e=>by have n:=litInjective 5 1 e;contradiction),sndPair,fstPair,negExtendNeg]
theorem expandAllPos (x a n i w:M):macroExpandM (rawPos (allN x a)) n i w=quantExtend (rawPos (allN x a)) w n:=by
  unfold macroExpandM;rw [principalAllPos,pv];dsimp only;rw [fstPair,ite_eq_right (show (lit 3:M)≠lit 2 from fun e=>by have n:=litInjective 3 2 e;contradiction),ite_eq_right (show (lit 3:M)≠O from fun e=>by have n:=litInjective 3 1 e;contradiction),sndPair,fstPair,quantExtendPos]
theorem expandAllNeg (x a n i w:M):macroExpandM (rawNeg (allN x a)) n i w=quantExtend (rawNeg (allN x a)) w n:=by
  unfold macroExpandM;rw [principalAllNeg,pv];dsimp only;rw [fstPair,ite_eq_right (show (lit 4:M)≠lit 2 from fun e=>by have n:=litInjective 4 2 e;contradiction),ite_eq_right (show (lit 4:M)≠O from fun e=>by have n:=litInjective 4 1 e;contradiction),sndPair,fstPair,quantExtendNeg]

/-- Shared actual local contract consumed by the common dispatcher.
A continue state is tag0; an existing ordinary identity state is tag1.
The endWord-word uses the original double disjunct convention (tag8);
a common normalization wrapper may split this into two unary steps. -/
def MacroLocal (valid:M→Prop)(endWord count:M→M)(rule step:M→M→M)(principal witness:M)(p i:M):Prop:=
  member principal (endWord p)∧rule p i=macroRuleViewM principal witness i∧F (principalM principal witness)≠Z∧
  ((F (step p i)=Z∧valid (G (step p i))∧endWord (G (step p i))=macroExpandM principal witness i (endWord p)∧count (G (step p i))<ₚcount p)∨
    (F (step p i)=O∧identityAdmitted (G (step p i))∧seqM (G (step p i))=macroExpandM principal witness i (endWord p)∧countM (G (step p i))<ₚcount p))

/-- Tag 0 continuation and tag 1 exit constructors preserve exactly
provided local conditions. These are reusable proof-data bridges,
not a replacement actual state grammar. -/
theorem macroContinueLocal (valid:M→Prop)(endWord count:M→M)(rule step:M→M→M)(principal witness p i q:M)
    (mem:member principal (endWord p))(hr:rule p i=macroRuleViewM principal witness i)(nz:F (principalM principal witness)≠Z)
    (hs:step p i=pairN Z q)(hv:valid q)(hw:endWord q=macroExpandM principal witness i (endWord p))(hc:count q<ₚcount p):
    MacroLocal valid endWord count rule step principal witness p i:=by
  unfold MacroLocal;rw [hs,fstPair,sndPair];exact ⟨mem,hr,nz,.inl ⟨rfl,hv,hw,hc⟩⟩
theorem macroExitLocal (valid:M→Prop)(endWord count:M→M)(rule step:M→M→M)(principal witness p i q:M)
    (mem:member principal (endWord p))(hr:rule p i=macroRuleViewM principal witness i)(nz:F (principalM principal witness)≠Z)
    (hs:step p i=pairN O q)(hv:identityAdmitted q)(hw:seqM q=macroExpandM principal witness i (endWord p))(hc:countM q<ₚcount p):
    MacroLocal valid endWord count rule step principal witness p i:=by
  unfold MacroLocal;rw [hs,fstPair,sndPair];exact ⟨mem,hr,nz,.inr ⟨rfl,hv,hw,hc⟩⟩
#print axioms macroContinueLocal
#print axioms expandConj
end PALogic.Spec.PA.Signed.MacroPrefix

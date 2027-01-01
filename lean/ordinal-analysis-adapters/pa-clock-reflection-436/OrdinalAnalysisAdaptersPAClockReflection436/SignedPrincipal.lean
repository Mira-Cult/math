import OrdinalAnalysisAdaptersPAClockReflection436.SignedSequents
import OrdinalAnalysisAdaptersPAModel436.PALogicalSize
import OrdinalAnalysisAdaptersPAModel436.PASafeNumeralsModel
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
namespace PALogic.Spec.PA.Signed
open Aperture.Bridge Aperture.Code Aperture.PRA Aperture.PRA.Packed
open PALogic.Spec.PA.NumericSyntax PALogic.Spec.PA.NumericSyntax.Model
open PALogic.Spec.PA.Certificate.NumericalCheck
open scoped Aperture.PRA.Packed
variable {M:Type} [Ops M] [Model M]
attribute [local instance] Classical.propDecidable
attribute [local irreducible] formSubPR logicalSizePR formHeightPR

/-- Finite Tait-rule view of the *literal* signed original PA syntax.
0=literal, 1=conjunction, 2=disjunction, 3=universal, 4=existential,
5=polarity flip at negation. Quantifier branches use actual raw
capture-safe numerical substitution; one common branch index is used
for both signs. -/
def principalNode {k:Nat}(tag : Nat)(a b:PR k):PR k:=pair (constant tag) (pair a b)
def principalPR :PR 2:=
  let A:=PR.proj (0:Fin 2)
  let sign:=one first A
  let raw:=one second A
  let tag:=one first raw
  let payload:=one second raw
  let a:=one first payload
  let b:=one second payload
  let inst:=two formSubPR b (pair a (one numeralRaw (.proj 1)))
  ltIf sign (constant 2)
    (eqIf tag (constant 3)
      (chooseZero sign (principalNode 2 (negativePR a) (positivePR b)) (principalNode 1 (positivePR a) (negativePR b)))
      (eqIf tag (constant 4)
        (principalNode 5 (chooseZero sign (negativePR payload) (positivePR payload)) .zero)
        (eqIf tag (constant 5)
          (chooseZero sign (principalNode 3 (positivePR inst) .zero) (principalNode 4 (negativePR inst) .zero))
          .zero)))
    .zero
def principalM (A i:M):M:=at2 principalPR A i
def rawPos (a:M):M:=pairN Z a
def rawNeg (a:M):M:=pairN O a
def pv (k:Nat)(a b:M):M:=pairN (lit k) (pairN a b)
def instRaw (x a i:M):M:=at2 formSubPR a (pairN x (at1 numeralRaw i))

private theorem condIf (a b c:M):cond a b c=if a=Z then b else c := by
  by_cases h:a=Z
  · rw [h,condZ,ite_eq_left (show (Z:M)=Z from rfl)]
  · rw [condNZ h,ite_eq_right h]
private theorem signedView (s a i:M):
    principalM (pairN s a) i=
    if s<ₚlit 2 then
      if F a=lit 3 then
        if s=Z then pv 2 (rawNeg (F (G a))) (rawPos (G (G a))) else pv 1 (rawPos (F (G a))) (rawNeg (G (G a)))
      else if F a=lit 4 then
        pv 5 (if s=Z then rawNeg (G a) else rawPos (G a)) Z
      else if F a=lit 5 then
        if s=Z then pv 3 (rawPos (instRaw (F (G a)) (G (G a)) i)) Z else pv 4 (rawNeg (instRaw (F (G a)) (G (G a)) i)) Z
      else Z
    else Z := by
  unfold principalM principalPR at2
  let v:=push (pairN s a) (push i Fin.elim0)
  change eval _ v=_
  have sg:eval (one first (.proj 0)) v=s:=by rw [oneE,Equations.proj,fE];exact fstPair _ _
  have two:eval (constant 2) v=lit 2:=constE _ _
  by_cases h:s<ₚlit 2
  · have lt:eval (one first (.proj 0)) v<ₚeval (constant 2) v:=by rw [sg,two];exact h
    rw [ltIfYes _ _ _ _ _ lt,ite_eq_left h]
    simp only [eqIfE',chooseE,oneE,twoE,Equations.proj,fE,gE,constE,pairE,Equations.zero,principalNode,positivePR,negativePR]
    have v0:v 0=pairN s a:=rfl
    have v1:v 1=i:=rfl
    simp only [v0,v1,fstPair,sndPair,condIf,rawPos,rawNeg,pv,instRaw]
    rfl
  · have le:eval (constant 2) v≤ₚeval (one first (.proj 0)) v:=by rw [sg,two];exact (leOrLt _ _).resolve_right h
    rw [ltIfNo _ _ _ _ _ le,ite_eq_right h,Equations.zero]
private theorem zeroLtTwo : (Z:M)<ₚlit 2:=leSucc (leZ _)
private theorem oneLtTwo : (O:M)<ₚlit 2:=by change S (S Z)≤ₚS (S Z);exact leR _
private theorem oneNZ : (O:M)≠Z:=Equations.nz _
private theorem litNe (a b:Nat)(h:a≠b):(lit a:M)≠lit b:=fun e=>h (litInjective a b e)
theorem principalImpPos (a b i:M):principalM (rawPos (pairN (lit 3) (pairN a b))) i=pv 2 (rawNeg a) (rawPos b) := by
  rw [rawPos,signedView,ite_eq_left zeroLtTwo,fstPair,ite_eq_left rfl,sndPair,fstPair,sndPair,ite_eq_left rfl]
theorem principalImpNeg (a b i:M):principalM (rawNeg (pairN (lit 3) (pairN a b))) i=pv 1 (rawPos a) (rawNeg b) := by
  rw [rawNeg,signedView,ite_eq_left oneLtTwo,fstPair,ite_eq_left rfl,sndPair,fstPair,sndPair,ite_eq_right oneNZ]
theorem principalNegPos (a i:M):principalM (rawPos (pairN (lit 4) a)) i=pv 5 (rawNeg a) Z := by
  rw [rawPos,signedView,ite_eq_left zeroLtTwo,fstPair,ite_eq_right (litNe 4 3 (by decide)),ite_eq_left rfl,sndPair,ite_eq_left rfl]
theorem principalNegNeg (a i:M):principalM (rawNeg (pairN (lit 4) a)) i=pv 5 (rawPos a) Z := by
  rw [rawNeg,signedView,ite_eq_left oneLtTwo,fstPair,ite_eq_right (litNe 4 3 (by decide)),ite_eq_left rfl,sndPair,ite_eq_right oneNZ]
theorem principalAllPos (x a i:M):principalM (rawPos (pairN (lit 5) (pairN x a))) i=pv 3 (rawPos (instRaw x a i)) Z := by
  rw [rawPos,signedView,ite_eq_left zeroLtTwo,fstPair,ite_eq_right (litNe 5 3 (by decide)),ite_eq_right (litNe 5 4 (by decide)),ite_eq_left rfl,sndPair,fstPair,sndPair,ite_eq_left rfl]
theorem principalAllNeg (x a i:M):principalM (rawNeg (pairN (lit 5) (pairN x a))) i=pv 4 (rawNeg (instRaw x a i)) Z := by
  rw [rawNeg,signedView,ite_eq_left oneLtTwo,fstPair,ite_eq_right (litNe 5 3 (by decide)),ite_eq_right (litNe 5 4 (by decide)),ite_eq_left rfl,sndPair,fstPair,sndPair,ite_eq_right oneNZ]

/-- The logical complexity, unlike the full syntax height, is invariant
under arbitrary numeral instantiation. -/
theorem principalAllBranchRank (x a i:M)(ha:at1 formHeightPR a≠Z):
    at1 logicalSizePR (instRaw x a i)<ₚat1 logicalSizePR (pairN (lit 5) (pairN x a)) := by
  rw [instRaw,logicalSizeSub _ _ _ ha,logicalSizeAll];exact leR _
theorem principalAllBranchValid (x a i:M)(ha:at1 formHeightPR a≠Z):at1 formHeightPR (instRaw x a i)≠Z:= by
  unfold instRaw
  apply formSubHeight
  · rw [numeralHeight];exact Equations.nz _
  · exact ha
theorem principalPosLiteral (a i:M)(h3:F a≠lit 3)(h4:F a≠lit 4)(h5:F a≠lit 5):principalM (rawPos a) i=Z := by
  rw [rawPos,signedView,ite_eq_left zeroLtTwo,ite_eq_right h3,ite_eq_right h4,ite_eq_right h5]
theorem principalPosShape (a i:M)(h:F (principalM (rawPos a) i)≠Z):
    F a=lit 3∨F a=lit 4∨F a=lit 5 := by
  by_cases h3:F a=lit 3
  · exact .inl h3
  by_cases h4:F a=lit 4
  · exact .inr (.inl h4)
  by_cases h5:F a=lit 5
  · exact .inr (.inr h5)
  · rw [principalPosLiteral a i h3 h4 h5,fstZ] at h
    contradiction
theorem principalPosTags (a i:M)(h:F (principalM (rawPos a) i)≠Z):
    F (principalM (rawPos a) i)=lit 2∨F (principalM (rawPos a) i)=lit 3∨F (principalM (rawPos a) i)=lit 5 := by
  have aeq:pairN (F a) (pairN (F (G a)) (G (G a)))=a:=by rw [decodePair,decodePair]
  rcases principalPosShape a i h with h3|h4|h5
  · rw [←aeq,h3,principalImpPos,pv,fstPair];exact .inl rfl
  · have e:pairN (lit 4) (G a)=a:=by rw [←h4,decodePair]
    rw [←e]
    rw [principalNegPos,pv,fstPair];exact .inr (.inr rfl)
  · rw [←aeq,h5,principalAllPos,pv,fstPair];exact .inr (.inl rfl)
theorem principalNegTags (a i:M)(h:F (principalM (rawPos a) i)≠Z):
    F (principalM (rawNeg a) i)=O∨F (principalM (rawNeg a) i)=lit 4∨F (principalM (rawNeg a) i)=lit 5 := by
  have aeq:pairN (F a) (pairN (F (G a)) (G (G a)))=a:=by rw [decodePair,decodePair]
  rcases principalPosShape a i h with h3|h4|h5
  · rw [←aeq,h3,principalImpNeg,pv,fstPair];exact .inl rfl
  · have e:pairN (lit 4) (G a)=a:=by rw [←h4,decodePair]
    rw [←e,principalNegNeg,pv,fstPair];exact .inr (.inr rfl)
  · rw [←aeq,h5,principalAllNeg,pv,fstPair];exact .inr (.inl rfl)
theorem impBranchValidRank (a b:M)(h:at1 formHeightPR (pairN (lit 3) (pairN a b))≠Z):
    at1 formHeightPR a≠Z∧at1 formHeightPR b≠Z∧
    at1 logicalSizePR a<ₚat1 logicalSizePR (pairN (lit 3) (pairN a b))∧
    at1 logicalSizePR b<ₚat1 logicalSizePR (pairN (lit 3) (pairN a b)) := by
  rw [formImp] at h
  have hv:=(bPos _ _).mp h
  rw [logicalSizeImp]
  exact ⟨hv.1,hv.2,leSucc (leParts _ _),leSucc (leParts' _ _)⟩
theorem negBranchValidRank (a:M)(h:at1 formHeightPR (pairN (lit 4) a)≠Z):
    at1 formHeightPR a≠Z∧at1 logicalSizePR a<ₚat1 logicalSizePR (pairN (lit 4) a) := by
  rw [formNeg] at h
  rw [logicalSizeNeg]
  exact ⟨(uPos _).mp h,leR _⟩
theorem allBranchValidRank (x a i:M)(h:at1 formHeightPR (pairN (lit 5) (pairN x a))≠Z):
    at1 formHeightPR (instRaw x a i)≠Z∧at1 logicalSizePR (instRaw x a i)<ₚat1 logicalSizePR (pairN (lit 5) (pairN x a)) := by
  rw [formAll] at h
  have hv:=(uPos _).mp h
  exact ⟨principalAllBranchValid _ _ _ hv,principalAllBranchRank _ _ _ hv⟩
#print axioms principalAllPos
#print axioms principalAllNeg
#print axioms principalAllBranchRank
#print axioms principalAllBranchValid
end PALogic.Spec.PA.Signed

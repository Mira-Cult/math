import OrdinalAnalysisAdaptersPAClockReflection436.PairedTerminalOutput
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 7000000
namespace PALogic.Spec.PA.Signed.PairedIdentity
open Aperture.Bridge Aperture.Code Aperture.PRA Aperture.PRA.Packed
open PALogic.Spec.PA.Signed PALogic.Spec.PA.Signed.Identity
open scoped Aperture.PRA.Packed
variable {M:Type} [Ops M] [Model M]
attribute [local instance] Classical.propDecidable
/-- Exact actual principal and common quantifier witness for the paired
identity proof state, with no semantic formula replacement. -/
def pairPrincipalPR :PR 1:=chooseZero phaseP (positivePR plusP) (negativePR minusP)
def pairWitnessPR :PR 2:=chooseZero (one phaseP (.proj 0)) (.proj 1) (one replyP (.proj 0))
def pairPrincipal (p:M):M:=at1 pairPrincipalPR p
def pairWitness (p i:M):M:=at2 pairWitnessPR p i

theorem pairPrincipalRead (p:M):pairPrincipal p=if phM p=Z then rawPos (plusM p) else rawNeg (minusM p):=by
  unfold pairPrincipal pairPrincipalPR at1
  simp only [chooseE,positivePR,negativePR,pairE,Equations.zero,constE]
  change cond (phM p) _ _=_
  by_cases h:phM p=Z
  · rw [h,condZ,ite_eq_left rfl];rfl
  · rw [condNZ h,ite_eq_right h];rfl

theorem pairWitnessRead (p i:M):pairWitness p i=if phM p=Z then i else replyM p:=by
  unfold pairWitness pairWitnessPR at2
  simp only [chooseE,oneE,Equations.proj]
  change cond (phM p) i (replyM p)=_
  by_cases h:phM p=Z
  · rw [h,condZ,ite_eq_left rfl]
  · rw [condNZ h,ite_eq_right h]

/-- Exact principal view, current-sequent membership, and signed child
word of every actual live paired identity step. The existing raw
positive implication rule appends both children; common proper proof
ABI may split that two-child step into two retained unary introductions. -/
theorem pairedLocalRule (q i:M)(h:pairedValid q)(nz:F (pairRule (G q) i)≠Z):
    let p:=G q
    let r:=pairRule p i
    member (pairPrincipal p) (seqM p)∧r=principalM (pairPrincipal p) (pairWitness p i)∧
    (F r=O∨F r=lit 2∨F r=lit 3∨F r=lit 4∨F r=lit 5)∧
    seqM (G (pairedAdvance q i))=
      if F r=lit 2 then consN (F (G r)) (consN (G (G r)) (seqM p))
      else let c:=if F r=O then if i=Z then F (G r) else G (G r) else F (G r)
           consN c (seqM p):=by
  dsimp only
  let p:=G q
  let d:=mateDecode (F q)
  have hv:d.Realizes p:=(mateRealizesExact _ _).mp h
  have hs:=hv.2.2.2
  rcases hs.2.2.1 with hz|ho
  · have eq:=pairRulePos p i hz
    have tags:=principalPosTags (plusM p) i (eq ▸ nz)
    have t:F (pairRule p i)=lit 2∨F (pairRule p i)=lit 3∨F (pairRule p i)=lit 5:=eq.symm ▸ tags
    change member (pairPrincipal p) (seqM p)∧pairRule p i=principalM (pairPrincipal p) (pairWitness p i)∧_∧_
    rw [pairPrincipalRead,pairWitnessRead,ite_eq_left hz,ite_eq_left hz]
    refine ⟨hs.1,eq,?_,?_⟩
    · rcases t with a|b|c
      · exact .inr (.inl a)
      · exact .inr (.inr (.inl b))
      · exact .inr (.inr (.inr (.inr c)))
    · have ne:F (pairRule p i)≠O:=by intro a;rcases t with b|b|b <;> have bad:=litInjective _ 1 (b.symm.trans a) <;> contradiction
      rw [pairedAdvanceRead,sndPair,pairNextPos p i hz nz,(pairNodeFields _ _ _ _ _).2.2.2.1]
      change consN (F (G (pairRule p i))) (if F (pairRule p i)=lit 2 then consN (G (G (pairRule p i))) (seqM p) else seqM p)=
        if F (pairRule p i)=lit 2 then consN (F (G (pairRule p i))) (consN (G (G (pairRule p i))) (seqM p)) else consN (if F (pairRule p i)=O then if i=Z then F (G (pairRule p i)) else G (G (pairRule p i)) else F (G (pairRule p i))) (seqM p)
      by_cases t:F (pairRule p i)=lit 2
      · rw [ite_eq_left t,ite_eq_left t]
      · rw [ite_eq_right t,ite_eq_right t,ite_eq_right ne]
  · have eq:=pairRuleNeg p i ho
    -- The matching positive principal was expanded at the recorded
    -- reply. Both source terms have the exact same outer logical tag.
    have same:F (plusM p)=F (minusM p):=by rw [hv.2.1,hv.2.2.1];exact mateTags d hv.1
    have pp:F (principalM (rawPos (plusM p)) (replyM p))≠Z:=(hs.2.2.2 ho).1
    have tagPos:=principalPosTags (plusM p) (replyM p) pp
    have shape:=principalPosShape (plusM p) (replyM p) pp
    have shapeNeg:F (minusM p)=lit 3∨F (minusM p)=lit 4∨F (minusM p)=lit 5:=same ▸ shape
    have t:F (pairRule p i)=O∨F (pairRule p i)=lit 4∨F (pairRule p i)=lit 5:=by
      rcases shapeNeg with H|H|H
      · have eg:minusM p=pairN (lit 3) (pairN (F (G (minusM p))) (G (G (minusM p)))):=by rw [decodePair,←H,decodePair]
        rw [eq,eg,principalImpNeg,pv,fstPair];exact .inl rfl
      · have eg:minusM p=pairN (lit 4) (G (minusM p)):=by rw [←H,decodePair]
        rw [eq,eg,principalNegNeg,pv,fstPair];exact .inr (.inr rfl)
      · have eg:minusM p=pairN (lit 5) (pairN (F (G (minusM p))) (G (G (minusM p)))):=by rw [decodePair,←H,decodePair]
        rw [eq,eg,principalAllNeg,pv,fstPair];exact .inr (.inl rfl)
    change member (pairPrincipal p) (seqM p)∧pairRule p i=principalM (pairPrincipal p) (pairWitness p i)∧_∧_
    rw [pairPrincipalRead,pairWitnessRead,ho,ite_eq_right (show (O:M)≠Z from Equations.nz _),ite_eq_right (show (O:M)≠Z from Equations.nz _)]
    refine ⟨hs.2.1,eq,?_,?_⟩
    · rcases t with a|b|c
      · exact .inl a
      · exact .inr (.inr (.inr (.inl b)))
      · exact .inr (.inr (.inr (.inr c)))
    · have ne:F (pairRule p i)≠lit 2:=by
        intro a;rcases t with b|b|b
        · have bad:=litInjective 1 2 (b.symm.trans a);contradiction
        · have bad:=litInjective 4 2 (b.symm.trans a);contradiction
        · have bad:=litInjective 5 2 (b.symm.trans a);contradiction
      rw [pairedAdvanceRead,sndPair,pairNextNeg p i ho nz,(pairNodeFields _ _ _ _ _).2.2.2.1,ite_eq_right ne]
#print axioms pairedLocalRule
end PALogic.Spec.PA.Signed.PairedIdentity

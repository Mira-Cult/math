import OrdinalAnalysisAdaptersPAClockReflection436.PairedIdentityCode
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 6000000
set_option linter.unusedSimpArgs false
namespace PALogic.Spec.PA.Signed.PairedIdentity
open Aperture.Bridge Aperture.Code Aperture.PRA Aperture.PRA.Packed
open PALogic.Spec.PA.Signed PALogic.Spec.PA.Signed.Identity PALogic.Spec.PA.NumericSyntax PALogic.Spec.PA.NumericSyntax.Model
open scoped Aperture.PRA.Packed
variable {M:Type} [Ops M] [Model M] {k:Nat}
attribute [local instance] Classical.propDecidable
attribute [local irreducible] principalPR logicalSizePR

/-- Phase-zero/phase-one membership invariant, independent of the
particular semantic equivalence used to synchronize the two formulas. -/
def sequentValid (p:M):Prop:=
  member (rawPos (plusM p)) (seqM p)∧member (rawNeg (minusM p)) (seqM p)∧
  (phM p=Z∨phM p=O)∧
  (phM p=O→let r:=principalM (rawPos (plusM p)) (replyM p)
    F r≠Z∧member (F (G r)) (seqM p)∧(F r=lit 2→member (G (G r)) (seqM p)))

theorem startSequent (a b w:M)(ha:member (rawPos a) w)(hb:member (rawNeg b) w):sequentValid (pairNodeM Z a b w Z):=by
  obtain ⟨ph,ap,bn,se,re⟩:=pairNodeFields (Z:M) a b w Z
  unfold sequentValid;rw [ph,ap,bn,se,re]
  exact ⟨ha,hb,.inl rfl,fun eq=>False.elim (Equations.nz _ eq.symm)⟩

theorem positiveSequent (p i:M)(h:sequentValid p)(hph:phM p=Z)(nz:F (pairRule p i)≠Z):sequentValid (pairNext p i):=by
  rw [pairNextPos p i hph nz]
  let r:=pairRule p i
  let w:=consN (F (G r)) (if F r=lit 2 then consN (G (G r)) (seqM p) else seqM p)
  obtain ⟨ph,ap,bn,se,re⟩:=pairNodeFields (O:M) (plusM p) (minusM p) w i
  unfold sequentValid;rw [ph,ap,bn,se,re]
  have preserve (a:M)(ha:member a (seqM p)):member a w:=by
    unfold w;apply memberTail
    split
    · exact memberTail _ _ _ ha
    · exact ha
  refine ⟨preserve _ h.1,preserve _ h.2.1,.inr rfl,fun _=>?_⟩
  have er:r=principalM (rawPos (plusM p)) i:=pairRulePos p i hph
  rw [←er]
  refine ⟨nz,?_ ,?_⟩
  · unfold w;exact memberHead _ _
  · intro h2;unfold w;rw [ite_eq_left h2];exact memberTail _ _ _ (memberHead _ _)

/-- The actual chosen negative child receives the positive counterpart
of its source branch. If their signed tags are opposite, the new
phase-zero invariant follows mechanically. -/
theorem negativeSequent (p i:M)(h:sequentValid p)(hph:phM p=O)(nz:F (pairRule p i)≠Z)
    (matched:F (pairRule p i)=O→F (principalM (rawPos (plusM p)) (replyM p))=lit 2)
    (opposite:
      let rp:=principalM (rawPos (plusM p)) (replyM p)
      let rn:=pairRule p i
      let ch:=if F rn=O then if i=Z then F (G rn) else G (G rn) else F (G rn)
      let cp:=if F rn=O then if i=Z then F (G rp) else G (G rp) else F (G rp)
      (F ch=Z∧F cp=O)∨(F ch=O∧F cp=Z)):
    sequentValid (pairNext p i):=by
  rw [pairNextNeg p i hph nz]
  let rp:=principalM (rawPos (plusM p)) (replyM p)
  let rn:=pairRule p i
  let ch:=if F rn=O then if i=Z then F (G rn) else G (G rn) else F (G rn)
  let cp:=if F rn=O then if i=Z then F (G rp) else G (G rp) else F (G rp)
  have mc:member cp (seqM p):=by
    obtain ⟨_,h1,h2⟩:=h.2.2.2 hph
    unfold cp;by_cases ht:F rn=O
    · rw [ite_eq_left ht];by_cases hz:i=Z
      · rw [ite_eq_left hz];exact h1
      · rw [ite_eq_right hz];exact h2 (matched ht)
    · rw [ite_eq_right ht];exact h1
  change sequentValid (pairNodeM Z (if F ch=Z then G ch else G cp) (if F ch=Z then G cp else G ch) (consN ch (seqM p)) Z)
  rcases opposite with ⟨hc,hp⟩|⟨hc,hp⟩
  · rw [ite_eq_left hc,ite_eq_left hc]
    apply startSequent
    · have e:rawPos (G ch)=ch:=by unfold rawPos;rw [←hc,decodePair]
      rw [e];exact memberHead _ _
    · have e:rawNeg (G cp)=cp:=by unfold rawNeg;rw [←hp,decodePair]
      rw [e];exact memberTail _ _ _ mc
  · have hn:F ch≠Z:=by rw [hc];exact Equations.nz _
    rw [ite_eq_right hn,ite_eq_right hn]
    apply startSequent
    · have e:rawPos (G cp)=cp:=by unfold rawPos;rw [←hp,decodePair]
      rw [e];exact memberTail _ _ _ mc
    · have e:rawNeg (G ch)=ch:=by unfold rawNeg;rw [←hc,decodePair]
      rw [e];exact memberHead _ _

/-- The actual terminal arithmetic proof chooses the true signed literal
from the two (possibly distinct) codes. Equality of atom truth is
proved separately from the shared substitution witness. -/
def pairTrueLiteralPR :PR 2:=eqIf (two atomTruthPR (one plusP (.proj 0)) (.proj 1)) (constant 1)
  (positivePR (one plusP (.proj 0))) (negativePR (one minusP (.proj 0)))
def pairTrueLiteral (p e:M):M:=at2 pairTrueLiteralPR p e

theorem pairTrueLiteralExact (p e:M):pairTrueLiteral p e=if atomTruth (plusM p) e then rawPos (plusM p) else rawNeg (minusM p):=by
  unfold pairTrueLiteral pairTrueLiteralPR at2
  simp only [eqIfE',twoE,oneE,Equations.proj,constE,pairE,Equations.zero,positivePR,negativePR]
  rfl

theorem pairedLeaf (p e:M)(h:sequentValid p)(same:atomTruth (plusM p) e↔atomTruth (minusM p) e):
    member (pairTrueLiteral p e) (seqM p)∧
    ((pairTrueLiteral p e=rawPos (plusM p)∧atomTruth (plusM p) e)∨
      (pairTrueLiteral p e=rawNeg (minusM p)∧¬atomTruth (minusM p) e)):=by
  rw [pairTrueLiteralExact]
  by_cases H:atomTruth (plusM p) e
  · rw [ite_eq_left H];exact ⟨h.1,.inl ⟨rfl,H⟩⟩
  · rw [ite_eq_right H];exact ⟨h.2.1,.inr ⟨rfl,fun e=>H (same.mpr e)⟩⟩
#print axioms positiveSequent
#print axioms negativeSequent
#print axioms pairedLeaf
end PALogic.Spec.PA.Signed.PairedIdentity

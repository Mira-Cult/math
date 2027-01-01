import OrdinalAnalysisAdaptersPAClockReflection436.PreproofIngress
import OrdinalAnalysisAdaptersPAClockReflection436.StepDownOrder
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 5000000
set_option linter.unusedTactic false
set_option linter.unusedSimpArgs false
namespace PALogic.Spec.PA.Signed.Preproof
open Aperture.Bridge Aperture.Code Aperture.PRA Aperture.PRA.Packed
open Aperture.PRA.Packed.BoundedGuard Aperture.Code.BoundedReceiptGuard
open Aperture.PRA.LiteralDiagonal.Model
open OrdinalProperties.Goodstein.Coded OrdinalProperties.Goodstein.Model
open BeeperPA.Ordinal.Coding BeeperPA.Ordinal.Coding.Model
open PALogic.Spec.PA.NumericSyntax PALogic.Spec.PA.Certificate.NumericalCheck
open scoped Aperture.PRA.Packed
variable {M:Type} [Ops M] [Model M]
attribute [local irreducible] checkedPR
attribute [local instance] Classical.propDecidable
local notation "tM" => fun p:M=>at1 tag p
local notation "lM" => fun p:M=>at1 leftP p
local notation "rM" => fun p:M=>at1 rightP p
local notation "uM" => fun p:M=>at1 auxP p
local notation "dM" => fun p:M=>at1 dataP p
private theorem litNe (a b:Nat)(h:a≠b):(lit a:M)≠lit b:=fun e=>h (litInjective a b e)
theorem ordinalIncrementStrict (a:M):lessM a (appendM a (consN Z Z))=O := by
  have onePos:lessM (Z:M) (consN Z Z)=O:=by rw [lessZeroLeft];exact Equations.nz _
  nth_rewrite 1 [←appendRightZero a]
  exact appendLess _ _ _ onePos
/-- Actual accepted Acc metadata inverts to the accepted child and
a genuine step-down receipt with bottom equal to that child's
ordinal successor. -/
theorem accRead (p:M)(h:metadataAccept p)(ht:tM p=lit 2):
    metadataAccept (lM p)∧
    Aperture.PRA.LiteralDiagonal.StepDown.stepAccept (uM p)∧
    Aperture.PRA.LiteralDiagonal.StepDown.bottomM (uM p)=appendM (ordM (lM p)) (consN Z Z)∧
    p=at3 accNodePR (dM p) (uM p) (lM p) := by
  have H:=(metadataLocal p).mp h
  simp only [metadataGuard,holdsM,oneBit] at H
  obtain ⟨_,_,H⟩:=H
  have reject (i:Nat)(hne:2≠i):¬holdsM metadataAccept (.proj 0) p (.equal tag (constant i)) := by
    simp only [holdsM]
    unfold at1
    rw [constE]
    intro hh;exact litNe 2 i hne (ht.symm.trans hh)
  have r0:¬holdsM metadataAccept (.proj 0) p (.equal tag .zero) := by
    simp only [holdsM]
    unfold at1
    rw [Equations.zero]
    intro hh;exact litNe 2 0 (by decide) (ht.symm.trans hh)
  have HH:holdsM metadataAccept (.proj 0) p accG:=by
    rcases H with hs|ha|hc|hcut|hi|hr|he
    · exact False.elim (r0 hs.1)
    · exact False.elim (reject 1 (by decide) ha.1)
    · exact hc
    · exact False.elim (reject 3 (by decide) hcut.1)
    · exact False.elim (reject 4 (by decide) hi.1)
    · exact False.elim (reject 5 (by decide) hr.1)
    · exact False.elim (reject 6 (by decide) he.1)
  simp only [accG,holdsM,oneBit,eqSelf,leGuard] at HH
  unfold at1 at HH
  simp only [oneE,twoE,Equations.proj,constE,incOrdinal,incE,pairE,Equations.zero,Aperture.PRA.Packed.Parametric.threeEActual] at HH
  exact ⟨HH.2.1.2,HH.2.2.1,HH.2.2.2.1,HH.2.2.2.2.2.symm⟩
theorem accOrdinalStrict (p:M)(h:metadataAccept p)(ht:tM p=lit 2):lessM (ordM (lM p)) (ordM p)=O := by
  obtain ⟨child,st,hb,eq⟩:=accRead p h ht
  have w:=Aperture.PRA.LiteralDiagonal.StepDown.stepOrder _ st
  rw [hb] at w
  have hlt:=ordinalIncrementStrict (ordM (lM p))
  have ordEq:ordM p=Aperture.PRA.LiteralDiagonal.StepDown.topM (uM p):=by
    nth_rewrite 1 [eq]
    unfold accNodePR at3 accEndPR
    simp only [nodeExact,oneE,Equations.proj,constE,Equations.zero]
    apply (nodeFields _ _ _ _ _ _ _ _ _).2.2.1
  rw [ordEq]
  rcases w with ew|lw
  · rw [←ew];exact hlt
  · exact lessTrans _ _ _ hlt lw
theorem cutRead (p:M)(h:metadataAccept p)(ht:tM p=lit 3):
    metadataAccept (lM p)∧metadataAccept (rM p)∧ordM (lM p)=ordM (rM p)∧
    p=at3 cutNodePR (dM p) (lM p) (rM p) := by
  have H:=(metadataLocal p).mp h
  simp only [metadataGuard,holdsM,oneBit] at H
  obtain ⟨_,_,H⟩:=H
  have reject (i:Nat)(hne:3≠i):¬holdsM metadataAccept (.proj 0) p (.equal tag (constant i)) := by
    simp only [holdsM]
    unfold at1
    rw [constE]
    intro hh;exact litNe 3 i hne (ht.symm.trans hh)
  have r0:¬holdsM metadataAccept (.proj 0) p (.equal tag .zero) := by
    simp only [holdsM]
    unfold at1
    rw [Equations.zero]
    intro hh;exact litNe 3 0 (by decide) (ht.symm.trans hh)
  have HH:holdsM metadataAccept (.proj 0) p cutG:=by
    rcases H with hs|ha|hc|hcut|hi|hr|he
    · exact False.elim (r0 hs.1)
    · exact False.elim (reject 1 (by decide) ha.1)
    · exact False.elim (reject 2 (by decide) hc.1)
    · exact hcut
    · exact False.elim (reject 4 (by decide) hi.1)
    · exact False.elim (reject 5 (by decide) hr.1)
    · exact False.elim (reject 6 (by decide) he.1)
  simp only [cutG,holdsM,oneBit,eqSelf] at HH
  unfold at1 at HH
  simp only [oneE,twoE,Equations.proj,constE,Equations.zero,Aperture.PRA.Packed.Parametric.threeEActual] at HH
  exact ⟨HH.2.1.2,HH.2.2.1.2,HH.2.2.2.2.1,HH.2.2.2.2.2.symm⟩

theorem cutOrdinalStrict (p:M)(h:metadataAccept p)(ht:tM p=lit 3):
    lessM (ordM (lM p)) (ordM p)=O∧lessM (ordM (rM p)) (ordM p)=O := by
  obtain ⟨_,_,ho,eq⟩:=cutRead p h ht
  have ordEq:ordM p=appendM (ordM (lM p)) (consN Z Z):=by
    nth_rewrite 1 [eq]
    exact (cutFields (dM p) (lM p) (rM p)).2.1
  rw [ordEq,←ho]
  exact ⟨ordinalIncrementStrict _,ordinalIncrementStrict _⟩

/-- Actual literal raw child selector for the two elementary descent
rules. No Step for seed, inversion, reduction or elimination is
asserted by this interface. -/
def elementaryChildPR :PR 2:=chooseZero (.proj 1) (one leftP (.proj 0)) (one rightP (.proj 0))
theorem elementaryChildExact (p i:M):at2 elementaryChildPR p i=if i=Z then lM p else rM p := by
  unfold elementaryChildPR at2
  simp only [chooseE,Equations.proj,oneE]
  change cond i (lM p) (rM p)=_
  rcases casesZS i with h|⟨a,h⟩
  · rw [h,condZ,ite_eq_left (show (Z:M)=Z from rfl)]
  · rw [h,condNZ (Equations.nz _),ite_eq_right (Equations.nz _)]
theorem elementaryChildDescent (p i:M)(h:metadataAccept p)(rule:(tM p=lit 2∧i=Z)∨tM p=lit 3):
    metadataAccept (at2 elementaryChildPR p i)∧lessM (ordM (at2 elementaryChildPR p i)) (ordM p)=O := by
  rw [elementaryChildExact]
  rcases rule with ⟨t,hz⟩|t
  · rw [ite_eq_left hz];exact ⟨(accRead p h t).1,accOrdinalStrict p h t⟩
  · have a:=cutRead p h t
    have d:=cutOrdinalStrict p h t
    by_cases hz:i=Z
    · rw [ite_eq_left hz];exact ⟨a.1,d.1⟩
    · rw [ite_eq_right hz];exact ⟨a.2.1,d.2⟩
#print axioms accRead
#print axioms accOrdinalStrict
#print axioms cutOrdinalStrict
#print axioms elementaryChildDescent
end PALogic.Spec.PA.Signed.Preproof

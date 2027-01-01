import OrdinalAnalysisAdaptersOrbitPositionsTyped436.ActualOccurrenceRoster
import OrdinalAnalysisAdaptersOrbitPositionsTyped436.GeneratedLowerExtract
import OrdinalAnalysisAdaptersOrbitPositionsTyped436.SelectedLiftRep
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3000000
namespace NativeLongAsk.IterativeCollapseTerms.Abstract
open NativeLongAsk.OrderSemantic.OrbitPosition
open IterativeCollapseTypes NativeLazyReceipt NativeQuery.NativeSelectedSemantics
variable {I : Index} (C : CoherentTags I) (e : Encoding I) (S : ImmediateSuccessors C) (q : Nat→Nat→Nat) (hq : HasTagCover C q)
variable (wf : WellFounded (@beforeTag I)) {g : Nat} (R : Nat→Nat→Nat)
variable (agree : ∀ i j,I.valid i=true→I.valid j=true→R i j=beforeNumeral I i j)
local notation "sys" => actualOccurrences C q g R e S hq

def ActualExtractAt (b : Tags I) : Prop := ∀ o,(sys).contains o b→∀ t p k,NumRep b.val k→SLocal wf sys b o t p→
  STree wf sys b t (.app (.app (fieldAt (arrows [CN,PL] L) 1 o.m) k) p)

include agree
/-- Same-class extraction by strictly decreasing actual occurrence
roots. Its lower branch reads the real dependent child record at the
normalized numeral; no syntactic equality of numeral representatives
or arbitrary package map is used. The lift at this class is already
established from strictly lower pack. -/
theorem actualExtractAt (b : Tags I) (lift : LiftPackageAt wf sys b) : ActualExtractAt C e S q hq wf (g:=g) R b := by
  intro o
  induction o using (rawOccurrenceWF sys wf).induction with
  | h o ih=>
    intro ho t p k hk rep
    rcases ho with h|h
    · change o.tag=b at h
      have origin : NodeOrigin g b.val (validNumeral I) R o.m o.childTerm := by
        rw [←h]; exact o.actual.1
      exact nodeExtractRootRep wf sys o h origin (by change validNumeral I b.val≠0; simp [validNumeral,b.property]) t p k hk rep
    · obtain ⟨kv,ke,kn⟩:=hk
      obtain ⟨pv,pe,pw,pr⟩:=(slocalEq wf sys b o t p).mp rep
      have ne : b.val≠o.tag.val := by
        intro eq
        have eq' : b=o.tag := Subtype.ext eq
        change beforeTag b o.tag at h
        rw [←eq'] at h
        exact wf.irrefl.irrefl _ h
      have hc:=containsNumeralAt R agree b.property o.tag.property (.inr h)
      refine streePrefix wf sys b _ (nodeExtractLowerLiteral o.actual.1 b.val (by change containsValue (validNumeral I) R o.tag.val b.val≠0; rw [hc];decide) ne k p kv pv ke kn pe pw) ?_
      let child := (sys).child o b h kv ⟨kv,.refl _,kn⟩
      refine streePrefix wf sys b _ (rawChildExtractPrefix (actualChildSelected e S hq o b h kv ⟨kv,.refl _,kn⟩)) ?_
      refine streePrefix wf sys b _ (rawChildExtractRead _ _ _ child.witness.value) ?_
      have hr : (sys).contains child b := (sys).childContains o b h kv ⟨kv,.refl _,kn⟩
      have rp : SLocal wf sys b child t (rawWApply (.app (rawBank pv) kv) child.m) := by
        have neq : (sys).tag o≠b := fun eq=>wf.irrefl.irrefl _ (eq ▸ h)
        simp only [neq,ite_false,h,dite_true] at pr
        exact pr kv ⟨kv,.refl _,kn⟩
      have er := ih child ((sys).childLess o b h kv ⟨kv,.refl _,kn⟩) hr t _ kv ⟨kv,.refl _,kn⟩ rp
      exact lift child hr t _ er

#print axioms actualExtractAt
end NativeLongAsk.IterativeCollapseTerms.Abstract

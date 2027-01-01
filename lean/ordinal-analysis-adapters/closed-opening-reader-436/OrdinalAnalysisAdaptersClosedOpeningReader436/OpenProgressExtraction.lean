import OrdinalAnalysisAdaptersClosedOpeningReader436.OpenProgressThreshold
import ParameterFreeReadersRank.FiniteCutCofinality
set_option autoImplicit false
set_option linter.unusedSectionVars false
namespace ParameterFreeReaders.Buchholz.ID.OpenProgress
open Ordinal ParameterFreeReaders.Buchholz
open scoped Ordinal
noncomputable section
variable (R : Nat→Nat→Prop) [IsWellOrder Nat R] (baseTruth : Nat→List Nat→Bool) (r p b : Nat)

def ordinalLabel {B : Bank} {truth : Nat→List Nat→Bool} (s : LegalNormalizedState B truth) : Ordinal :=
  Ordinal.typein countableRelation (⟨s.raw.term,s.legal,s.countable⟩ : CountableTerm)

theorem childLabelStrict {B : Bank} {truth : Nat→List Nat→Bool} {s : LegalNormalizedState B truth} (c : LegalChild s) :
    ordinalLabel c.next<ordinalLabel s := (Ordinal.typein_lt_typein countableRelation).2 c.strict

/-- One shared normalized proof object, valid under every threshold valuation.
Normalization is syntactically independent of the valuation. -/
def UniformIndex (B : Bank) (q : Proof) : Prop := ∀ y,LogicalIndex B (thresholdTruth R baseTruth p y) 0 q

theorem uniformChild {B : Bank} {s q : Proof} {n : Nat} (hB : B.scoped)
    (hi : UniformIndex R baseTruth p B s) (h : ActualChoice B baseTruth s n q) : UniformIndex R baseTruth p B q := by
  intro y
  apply ActualChoice.index hB (hi y)
  unfold ActualChoice at h ⊢
  rw [s.headTruthIndependent B (thresholdTruth R baseTruth p y) baseTruth]
  exact h

theorem uniformGood {B : Bank} (hB : B.scoped) {s : Proof} (hi : UniformIndex R baseTruth p B s) (y : Nat) :
    (s.expose B baseTruth).good B (thresholdTruth R baseTruth p y) (s.sequent B) := by
  rw [s.exposeTruthIndependent B baseTruth (thresholdTruth R baseTruth p y)]
  exact Proof.exposeGood B hB _ _ (hi y).valid (hi y).closed

/-- Actual normalized proof elimination for the open progression
sequent. Every threshold has an ordinal position in a suborder bounded
by omega raised to the conventional label of the *same* proof state. -/
theorem actualThresholdRank (hpr : r≠p) (hR : ∀ z x,baseTruth r [z,x]=true ↔ R z x)
    {B : Bank} (hB : B.scoped) (s : LegalNormalizedState B baseTruth)
    (hi : UniformIndex R baseTruth p B s.raw.proof) (hΓ : AllowedSequent r p (s.raw.proof.sequent B)) :
    orderType R (thresholds R baseTruth r p b (s.raw.proof.sequent B))≤ω^ordinalLabel s := by
  let target := s.raw.proof.sequent B
  have general (a : Ordinal) : ∀ s : LegalNormalizedState B baseTruth, ordinalLabel s=a →
      UniformIndex R baseTruth p B s.raw.proof → AllowedSequent r p (s.raw.proof.sequent B) →
      orderType R (thresholds R baseTruth r p b (s.raw.proof.sequent B))≤ω^a := by
    induction a using WellFoundedLT.induction with
    | ind a ih =>
      intro s ha hi hΓ
      let Γ := s.raw.proof.sequent B
      have hg := uniformGood R baseTruth p hB hi 0
      have hc := s.raw.proof.exposeComplete B baseTruth
      cases he : s.raw.proof.expose B baseTruth with
      | ax Δ =>
        have hd : ∀ y,ClosedAxValid (thresholdTruth R baseTruth p y) Δ := by
          intro y; have H:=uniformGood R baseTruth p hB hi y; rw [he] at H; exact H.1
        rw [he] at hg
        have hzero := emptyType R (I:=thresholds R baseTruth r p b Γ) (axThresholdEmpty R baseTruth r p b hg.2 hd)
        exact hzero ▸ zero_le
      | rep q =>
        rw [he] at hg
        have headEq : s.raw.proof.head B baseTruth=.repetition q := by unfold Proof.head; rw [he]; rfl
        let child := s.repChild q headEq
        have hlabel := childLabelStrict child
        rw [ha] at hlabel
        have hI : UniformIndex R baseTruth p B child.next.raw.proof := uniformChild R baseTruth p hB hi (n:=0) (by unfold ActualChoice Proof.head;rw [he];exact ⟨rfl,rfl⟩)
        have hA : AllowedSequent r p (child.next.raw.proof.sequent B) := fun f hf=>hΓ _ (hg.2.2 _ hf)
        have hb := ih _ hlabel child.next rfl hI hA
        exact (subsetType R (I:=thresholds R baseTruth r p b Γ) (J:=thresholds R baseTruth r p b (child.next.raw.proof.sequent B))
          (fun y hy=>thresholdsSub _ _ _ _ _ hg.2.2 y hy)).trans (hb.trans (opow_le_opow_right omega0_pos hlabel.le))
      | ordinary rule children =>
        rw [he] at hg hc
        have hdegree := s.raw.proof.exposeDegreeLE B baseTruth
        rw [he,(hi 0).degreeZero] at hdegree
        have hzero : rule.complex=false := by
          cases e : rule.complex with
          | false => rfl
          | true => simp [Exposure.degree,Exposure.complex,e] at hdegree
        have headEq : s.raw.proof.head B baseTruth=.ordinary children := by unfold Proof.head; rw [he]; rfl
        have allBound (n : Nat) (hn : rule.accepts n) : orderType R (thresholds R baseTruth r p b (Γ++rule.minor B n))<ω^a := by
          obtain ⟨q,hq⟩:=hc n hn
          let child := s.ordChild children headEq n q hq
          have hlabel := childLabelStrict child
          rw [ha] at hlabel
          have hI : UniformIndex R baseTruth p B child.next.raw.proof := uniformChild R baseTruth p hB hi (n:=n) (by unfold ActualChoice Proof.head;rw [he];exact hq)
          have hsub : (child.next.raw.proof.sequent B).Sub (Γ++rule.minor B n) := (hg.2.2 n q hq).2.2
          have hA := minorAllowed rule hΓ hg.2.1 hg.1 hzero n
          have hchildA : AllowedSequent r p (child.next.raw.proof.sequent B) := fun f hf=>hA _ (hsub _ hf)
          have hb := ih _ hlabel child.next rfl hI hchildA
          exact (subsetType R (I:=thresholds R baseTruth r p b (Γ++rule.minor B n))
            (J:=thresholds R baseTruth r p b (child.next.raw.proof.sequent B))
            (fun y hy=>thresholdsSub _ _ _ _ _ hsub y hy)).trans_lt (hb.trans_lt ((opow_lt_opow_iff_right one_lt_omega0).2 hlabel))
        have hpos : 0<a := by
          have hn : rule.accepts 0 := by cases rule <;> simp [OrdinaryRule.accepts]
          obtain ⟨q,hq⟩:=hc 0 hn
          let c:=s.ordChild children headEq 0 q hq
          exact zero_le.trans_lt (ha ▸ childLabelStrict c)
        exact ordinaryThresholdBound R baseTruth r p b hpr hR B Γ rule hΓ hg.2.1 hg.1 hzero a hpos allBound
      | high i a q E k =>
        have hn := (Proof.indexExposed B hB _ (hi 0)).1
        rw [s.raw.proof.exposeTruthIndependent B (thresholdTruth R baseTruth p 0) baseTruth,he] at hn
        exact False.elim (by exact Nat.not_lt_zero _ hn)
  exact general _ s rfl hi hΓ

#print axioms actualThresholdRank
end
end ParameterFreeReaders.Buchholz.ID.OpenProgress
